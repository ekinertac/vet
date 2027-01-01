// A folder with results that cost time, for all projects of one user. A name is a hash of
// everything that the result depends on, so an entry is never out of date. The index of
// `remember.rs` and the image of `load.rs` are the exceptions: their names say only which file they
// are for, and they have a key for each result inside.
//
// Called by: `quick.rs`, for the parts of a program and its image, and `remember.rs`, for the
// results of `vet check`. Depends on: the file system only.
//
// Where: always in a subfolder `vet-cache`, of `VET_CACHE`, or else of `~/Library/Caches` on
// macOS and `~/.cache` elsewhere. It can be deleted at any time. An empty `VET_CACHE` means no
// cache.
//
// Constraints:
// - `VET_CACHE` can name a folder with files of the user. So everything is in the subfolder, and
//   Vet removes or replaces only names of exactly its own form: `is_entry`, `is_temporary` and
//   `TOTAL`.
// - A cache can only save time. Each failure here, such as a full disk, means "not found" or
//   "not kept", and never an error for the user.
// - An entry goes to a temporary file and then gets its name in one step. So several `vet` can
//   work at the same time, and a kill leaves no half entry under a real name.
// - The file begins with a hash of its name and its content. After a power failure a file can
//   have the right size and wrong bytes, and those would run as code. An entry of `put_pieces`
//   has check values of its own.
// - Vet runs what is in here. So the folder must belong to the user, and nobody else may
//   write to it or replace it. Otherwise there is no cache.
// - The oldest entries go away when all together are larger than the limit. `get` renews the
//   time of an entry at most once an hour, because that costs more than to read it.
// - To list the folder takes some ms with thousands of entries. So `TOTAL` holds the size of all,
//   and each run that adds something adds to it, under a lock.

use std::fs::{DirEntry, File, Metadata, OpenOptions};
use std::hash::{DefaultHasher, Hasher};
use std::io::{Read, Seek, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

const FOLDER: &str = "vet-cache";
/// A program with 100,000 lines needs about 65 MB, half of it for its image, and a change of one
/// function about 50 KB. One with 1,000,000 lines needs about 650 MB. With a limit below that, each
/// run would remove what the next one needs, and take as long as the first one. After a clean-up
/// three quarters stay, so it must fit in those.
const LIMIT_MB: u64 = 1000;
const HOUR: Duration = Duration::from_secs(3600);
const TOTAL: &str = "total.vet-cache";
const ENTRY: &str = ".vet-part";
const TEMPORARY: &str = ".vet-tmp";
/// Changes when the form of an entry changes.
const MAGIC: &[u8; 8] = b"vet-c 1\n";
const HEAD: usize = MAGIC.len() + 8;

pub struct Cache {
    /// `None` keeps nothing.
    folder: Option<PathBuf>,
    /// In bytes on the disk.
    limit: u64,
    /// The bytes that this process added.
    added: AtomicU64,
    /// The number of the next temporary file.
    next: AtomicU64,
}

/// The name of an entry: `hash` as text.
pub fn key(parts: &[&[u8]]) -> String {
    format!("{:032x}", hash(parts))
}

/// 128 bits that depend on each of these texts. With 64 bits, a million entries would have two
/// equal ones about once in 40 million folders. 128 bits put that out of reach.
pub fn hash(parts: &[&[u8]]) -> u128 {
    let half = |start: u8| {
        let mut h = DefaultHasher::new();
        h.write_u8(start);
        for part in parts {
            // The size keeps ["ab", "c"] and ["a", "bc"] apart.
            h.write_usize(part.len());
            h.write(part);
        }
        h.finish()
    };
    u128::from(half(1)) << 64 | u128::from(half(2))
}

fn is_entry(name: &str) -> bool {
    name.strip_suffix(ENTRY).is_some_and(|key| key.len() == 32 && key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
}

/// The number of a process and a counter.
fn is_temporary(name: &str) -> bool {
    let is_number = |n: &str| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
    name.strip_suffix(TEMPORARY).and_then(|n| n.split_once('-')).is_some_and(|(process, count)| is_number(process) && is_number(count))
}

fn check_value(key: &str, content: &[u8]) -> [u8; 8] {
    let mut h = DefaultHasher::new();
    h.write(key.as_bytes());
    h.write(content);
    h.finish().to_le_bytes()
}

/// A file uses whole blocks of the disk.
fn on_disk(bytes: u64) -> u64 {
    bytes.next_multiple_of(4096)
}

impl Cache {
    /// The cache of the user.
    pub fn open() -> Cache {
        let home = |inside: &str| std::env::var_os("HOME").filter(|h| !h.is_empty()).map(|h| Path::new(&h).join(inside));
        let place = match std::env::var_os("VET_CACHE") {
            Some(place) => Some(PathBuf::from(place)).filter(|p| !p.as_os_str().is_empty()),
            None if cfg!(target_os = "macos") => home("Library/Caches"),
            None => std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).filter(|p| p.is_absolute()).or_else(|| home(".cache")),
        };
        let megabytes = std::env::var("VET_CACHE_MB").ok().and_then(|n| n.parse::<u64>().ok()).unwrap_or(LIMIT_MB);
        Cache::at(place, megabytes.saturating_mul(1 << 20))
    }

    /// The cache in the subfolder of `place`.
    pub fn at(place: Option<PathBuf>, limit: u64) -> Cache {
        let folder = place.map(|p| p.join(FOLDER)).filter(|f| is_safe(f));
        Cache { folder, limit, added: AtomicU64::new(0), next: AtomicU64::new(0) }
    }

    /// Whether anything can be kept, so that nobody works for a cache that is not there.
    pub fn is_open(&self) -> bool {
        self.folder.is_some()
    }

    pub fn get(&self, key: &str) -> Option<Vec<u8>> {
        let mut file = self.get_file(key)?;
        let mut bytes = Vec::with_capacity(file.metadata().map_or(0, |data| data.len() as usize));
        file.read_to_end(&mut bytes).ok()?;
        if bytes.len() < HEAD || !bytes.starts_with(MAGIC) || bytes[MAGIC.len()..HEAD] != check_value(key, &bytes[HEAD..]) {
            // Damaged. The next `put` replaces it.
            return None;
        }
        bytes.drain(..HEAD);
        Some(bytes)
    }

    /// The file of an entry from `put_pieces`. The caller must find damage itself.
    pub fn get_file(&self, key: &str) -> Option<File> {
        let file = File::open(self.folder.as_ref()?.join(format!("{key}{ENTRY}"))).ok()?;
        if file.metadata().is_ok_and(|data| is_old(&data)) {
            let _ = file.set_modified(SystemTime::now());
        }
        Some(file)
    }

    pub fn put(&self, key: &str, content: &[u8]) {
        self.put_pieces(key, &[MAGIC, &check_value(key, content), content]);
    }

    /// Whether an image of this size leaves enough room for the parts in it, which need about as much.
    pub fn has_room_for(&self, bytes: usize) -> bool {
        self.is_open() && bytes as u64 <= self.limit / 3
    }

    /// An entry without the head of `put`, for a large one that several threads read.
    pub fn put_pieces(&self, key: &str, pieces: &[&[u8]]) {
        let Some(folder) = &self.folder else { return };
        let temporary = folder.join(format!("{}-{}{TEMPORARY}", std::process::id(), self.next.fetch_add(1, Ordering::Relaxed)));
        let written = private().create(true).truncate(true).open(&temporary).and_then(|mut file| pieces.iter().try_for_each(|piece| file.write_all(piece)));
        if written.and_then(|()| std::fs::rename(&temporary, folder.join(format!("{key}{ENTRY}")))).is_err() {
            let _ = std::fs::remove_file(&temporary);
            return;
        }
        let size = on_disk(pieces.iter().map(|piece| piece.len() as u64).sum());
        // Not only at the end: a build that is killed must not leave much that nobody counted.
        if self.added.fetch_add(size, Ordering::Relaxed) + size > self.limit / 20 {
            self.clean();
        }
    }

    /// Counts what this process added, and removes the oldest entries if there is too much. For
    /// the end of a run.
    pub fn clean(&self) {
        let Some(folder) = &self.folder else { return };
        let added = self.added.swap(0, Ordering::Relaxed);
        if added > 0 && self.count(folder, added).is_err() {
            self.remove_oldest(folder);
        }
    }

    /// `TOTAL` has two numbers: the size of all entries, and the second when they were listed.
    fn count(&self, folder: &Path, added: u64) -> std::io::Result<()> {
        let mut file = private().read(true).create(true).truncate(false).open(folder.join(TOTAL))?;
        // Another `vet` holds it for some ms at most, and the system gives it back after a kill.
        // A disk without locks can only make the number wrong for an hour.
        let _ = file.lock();
        let mut text = String::new();
        file.read_to_string(&mut text)?;
        let mut numbers = text.split(' ').map_while(|n| n.parse::<u64>().ok());
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |t| t.as_secs());
        let (total, listed) = match (numbers.next(), numbers.next()) {
            // The list corrects what kills, damaged entries and the user changed.
            (Some(total), Some(listed)) if total.saturating_add(added) <= self.limit && now.saturating_sub(listed) < HOUR.as_secs() => (total + added, listed),
            _ => (self.remove_oldest(folder), now),
        };
        file.rewind()?;
        file.set_len(0)?;
        write!(file, "{total} {listed}")
    }

    /// Lists the folder and returns the size of what stays.
    fn remove_oldest(&self, folder: &Path) -> u64 {
        let mut entries = vec![];
        for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            let Some((name, data)) = file(&entry) else { continue };
            if is_entry(&name) {
                entries.push((data.modified().unwrap_or(SystemTime::UNIX_EPOCH), on_disk(data.len()), entry.path()));
            } else if is_temporary(&name) && is_old(&data) {
                // Left by a kill. A young one can belong to a `vet` that runs.
                let _ = std::fs::remove_file(entry.path());
            }
        }
        let mut total: u64 = entries.iter().map(|(_, size, _)| size).sum();
        if total <= self.limit {
            return total;
        }
        entries.sort();
        for (_, size, path) in entries {
            // More than needed, or each build would have to remove something.
            if total <= self.limit / 4 * 3 {
                break;
            }
            if std::fs::remove_file(path).is_ok() {
                total -= size;
            }
        }
        total
    }
}

/// The name and the data of a normal file, and not of a link or a folder.
fn file(entry: &DirEntry) -> Option<(String, Metadata)> {
    let data = entry.metadata().ok().filter(Metadata::is_file)?;
    Some((entry.file_name().into_string().ok()?, data))
}

fn is_old(data: &Metadata) -> bool {
    data.modified().is_ok_and(|time| time.elapsed().is_ok_and(|age| age > HOUR))
}

/// For a file that only the user can read.
fn private() -> OpenOptions {
    let mut options = OpenOptions::new();
    options.write(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    options
}

/// Makes the folder if it is not there. False if other users could put code into it.
#[cfg(unix)]
fn is_safe(folder: &Path) -> bool {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    unsafe extern "C" {
        safe fn geteuid() -> u32;
    }
    let Some(parent) = folder.parent() else { return false };
    if !folder.exists() {
        let _ = std::fs::create_dir_all(parent);
        let _ = std::fs::DirBuilder::new().mode(0o700).create(folder);
    }
    // Who can write to the parent can put another folder in the place of this one. In a sticky
    // folder such as `/tmp`, only the owner can.
    let is_kept = parent.metadata().is_ok_and(|data| {
        let is_closed = data.mode() & 0o022 == 0 && !has_access_for_others(parent);
        [0, geteuid()].contains(&data.uid()) && (is_closed || data.mode() & 0o1000 != 0)
    });
    // Not through a link: somebody else could own it and change where it goes.
    let is_ours = std::fs::symlink_metadata(folder).is_ok_and(|data| data.is_dir() && data.uid() == geteuid() && data.mode() & 0o022 == 0);
    is_kept && is_ours && !has_access_for_others(folder)
}

/// Without owners and modes, nobody knows who can write here.
#[cfg(not(unix))]
fn is_safe(_: &Path) -> bool {
    false
}

/// Whether an access list of macOS allows something that the mode does not show. The lists that
/// macOS itself puts on folders of the user only forbid.
#[cfg(target_os = "macos")]
fn has_access_for_others(folder: &Path) -> bool {
    use std::ffi::{c_char, c_int, c_void, CStr, CString};
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn acl_get_file(path: *const c_char, kind: c_int) -> *mut c_void;
        fn acl_to_text(list: *mut c_void, size: *mut isize) -> *mut c_char;
        fn acl_free(memory: *mut c_void) -> c_int;
    }
    const ACL_TYPE_EXTENDED: c_int = 0x100;
    let Ok(path) = CString::new(folder.as_os_str().as_bytes()) else { return true };
    // SAFETY: `path` ends with a zero byte, and each result is checked, used and freed once.
    unsafe {
        let list = acl_get_file(path.as_ptr(), ACL_TYPE_EXTENDED);
        if list.is_null() {
            return false;
        }
        let text = acl_to_text(list, std::ptr::null_mut());
        let allows = text.is_null() || CStr::from_ptr(text).to_bytes().windows(5).any(|w| w == b"allow");
        if !text.is_null() {
            acl_free(text.cast());
        }
        acl_free(list);
        allows
    }
}

/// Elsewhere, an access list that lets somebody write also sets the bit of the group.
#[cfg(all(unix, not(target_os = "macos")))]
fn has_access_for_others(_: &Path) -> bool {
    false
}
