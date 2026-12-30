// A folder with results that cost time, for all projects of one user. A name is a hash of
// everything that the result depends on, so an entry is never out of date.
//
// Called by: `quick.rs`, for the parts of a program. Depends on: the file system only.
//
// Where: `VET_CACHE`, or else `~/Library/Caches/vet` on macOS and `~/.cache/vet` elsewhere.
// It can be deleted at any time. An empty `VET_CACHE` means no cache.
//
// Constraints:
// - A cache can only save time. Each failure here, such as a full disk, means "not found" or
//   "not kept", and never an error for the user.
// - An entry goes to a temporary file and then gets its name in one step. So several `vet` can
//   work at the same time, and a kill leaves no half entry under a real name.
// - The file begins with a hash of its name and its content. After a power failure a file can
//   have the right size and wrong bytes, and those would run as code.
// - Vet runs what is in here. So the folder must belong to the user, and nobody else may
//   write to it. Otherwise there is no cache.
// - The oldest entries go away when all together are larger than the limit. `get` renews the
//   time of an entry at most once an hour, because that costs more than to read it.

use std::hash::{DefaultHasher, Hasher};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

/// All parts of a program with 100,000 lines need about 30 MB, and a change of one function
/// about 50 KB. So this holds the work of days, and nobody has to think about its size.
const LIMIT_MB: u64 = 200;
const HOUR: Duration = Duration::from_secs(3600);
/// Its time says when the folder was cleaned.
const CLEANED: &str = "cleaned";
/// Changes when the form of an entry changes.
const MAGIC: &[u8; 8] = b"vet-c 1\n";
const HEAD: usize = MAGIC.len() + 8;

pub struct Cache {
    /// `None` keeps nothing.
    folder: Option<PathBuf>,
    /// In bytes.
    limit: u64,
    /// The bytes that this process added.
    added: AtomicU64,
    /// The number of the next temporary file.
    next: AtomicU64,
}

/// The name of an entry: 128 bits that depend on each of these texts. With 64 bits, a million
/// entries would have two equal ones about once in 40 million folders. 128 bits put that
/// out of reach.
pub fn key(parts: &[&[u8]]) -> String {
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
    format!("{:016x}{:016x}", half(1), half(2))
}

fn is_key(name: &str) -> bool {
    name.len() == 32 && name.bytes().all(|b| b.is_ascii_hexdigit())
}

fn check_value(key: &str, content: &[u8]) -> [u8; 8] {
    let mut h = DefaultHasher::new();
    h.write(key.as_bytes());
    h.write(content);
    h.finish().to_le_bytes()
}

impl Cache {
    /// The cache of the user.
    pub fn open() -> Cache {
        let home = |inside: &str| std::env::var_os("HOME").filter(|h| !h.is_empty()).map(|h| Path::new(&h).join(inside));
        let folder = match std::env::var_os("VET_CACHE") {
            Some(folder) => Some(PathBuf::from(folder)).filter(|f| !f.as_os_str().is_empty()),
            None if cfg!(target_os = "macos") => home("Library/Caches/vet"),
            None => std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).filter(|f| f.is_absolute()).or_else(|| home(".cache")).map(|f| f.join("vet")),
        };
        let megabytes = std::env::var("VET_CACHE_MB").ok().and_then(|n| n.parse::<u64>().ok()).unwrap_or(LIMIT_MB);
        Cache::at(folder, megabytes.saturating_mul(1 << 20))
    }

    pub fn at(folder: Option<PathBuf>, limit: u64) -> Cache {
        Cache { folder: folder.filter(|f| is_safe(f)), limit, added: AtomicU64::new(0), next: AtomicU64::new(0) }
    }

    pub fn get(&self, key: &str) -> Option<Vec<u8>> {
        let path = self.folder.as_ref()?.join(key);
        let mut bytes = std::fs::read(&path).ok()?;
        if bytes.len() < HEAD || !bytes.starts_with(MAGIC) || bytes[MAGIC.len()..HEAD] != check_value(key, &bytes[HEAD..]) {
            // Damaged. The next `put` replaces it.
            return None;
        }
        if age(&path).is_some_and(|age| age > HOUR) {
            let _ = std::fs::File::open(&path).and_then(|f| f.set_modified(SystemTime::now()));
        }
        bytes.drain(..HEAD);
        Some(bytes)
    }

    pub fn put(&self, key: &str, content: &[u8]) {
        let Some(folder) = &self.folder else { return };
        let temporary = folder.join(format!("{}-{}.tmp", std::process::id(), self.next.fetch_add(1, Ordering::Relaxed)));
        let written = std::fs::File::create(&temporary).and_then(|mut file| {
            file.write_all(MAGIC)?;
            file.write_all(&check_value(key, content))?;
            file.write_all(content)
        });
        if written.and_then(|()| std::fs::rename(&temporary, folder.join(key))).is_err() {
            let _ = std::fs::remove_file(&temporary);
            return;
        }
        self.added.fetch_add(content.len() as u64, Ordering::Relaxed);
    }

    /// Removes the oldest entries if there is too much. Looks only once an hour, or after a
    /// large addition, because it must ask for the size of every entry.
    pub fn clean(&self) {
        let Some(folder) = &self.folder else { return };
        let added = self.added.load(Ordering::Relaxed);
        let mark = folder.join(CLEANED);
        if added == 0 || added < self.limit / 20 && age(&mark).is_some_and(|age| age < HOUR) {
            return;
        }
        let _ = std::fs::write(&mark, "");
        let mut entries = vec![];
        for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            let (name, Ok(data)) = (entry.file_name(), entry.metadata()) else { continue };
            let name = name.to_string_lossy();
            let time = data.modified().unwrap_or(SystemTime::UNIX_EPOCH);
            if is_key(&name) {
                entries.push((time, data.len(), entry.path()));
            } else if name.ends_with(".tmp") && time.elapsed().is_ok_and(|age| age > HOUR) {
                // Left by a kill. A young one can belong to a `vet` that runs.
                let _ = std::fs::remove_file(entry.path());
            }
        }
        let mut size: u64 = entries.iter().map(|(_, size, _)| size).sum();
        if size <= self.limit {
            return;
        }
        entries.sort();
        for (_, bytes, path) in entries {
            // A little more than needed, or each build would have to remove something.
            if size <= self.limit / 4 * 3 {
                break;
            }
            let _ = std::fs::remove_file(path);
            size -= bytes;
        }
    }
}

fn age(path: &Path) -> Option<Duration> {
    path.metadata().ok()?.modified().ok()?.elapsed().ok()
}

/// Makes the folder if it is not there. False if other users could put code into it.
#[cfg(unix)]
fn is_safe(folder: &Path) -> bool {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    unsafe extern "C" {
        safe fn geteuid() -> u32;
    }
    if !folder.exists() {
        if let Some(parent) = folder.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let _ = std::fs::DirBuilder::new().mode(0o700).create(folder);
    }
    // Not through a link: somebody else could own it and change where it goes.
    std::fs::symlink_metadata(folder).is_ok_and(|data| data.is_dir() && data.uid() == geteuid() && data.mode() & 0o022 == 0)
}

/// Without owners and modes, nobody knows who can write here.
#[cfg(not(unix))]
fn is_safe(_: &Path) -> bool {
    false
}
