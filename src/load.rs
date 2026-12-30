// Puts the finished parts of a quick build into the memory of this process and runs them.
// It does the work of a linker and of the system's loader, for the few forms that Clang
// writes for a Vet program on Apple Silicon.
//
// Called by: `quick.rs`, which explains why. Depends on: the C library.
//
// Memory, in one block:
//   code and constants of all parts | stubs | variables and tables with addresses
// The first two can be run and not written. The last one can be written and not run. No memory
// is ever both.
//
// Constraints:
// - Everything that is not known here is refused before the program runs: a kind of section, a
//   kind of address, a symbol that nobody has, a symbol that two parts have. The caller then uses
//   the linker. So a new Clang or a sanitizer makes `vet run` slower, but never wrong.
// - A call reaches 128 MB. The C library is farther away, so a call to it goes to a stub, which
//   holds the whole address.
// - The runtime finds the function of an address with `dladdr`, for the report R006. The system
//   does not know this code, so the program gets `find_symbol` in its place. It runs
//   in a signal handler: it takes no memory and no lock.
// - The program ends this process, and nothing here is freed. Its `main` returns the exit code.

use std::convert::Infallible;
use std::ffi::OsString;

/// Runs the program with `args` and does not return. Gives the parts back if it cannot.
#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
pub fn run(objects: Vec<Vec<u8>>, _: &[OsString]) -> Result<Infallible, Vec<Vec<u8>>> {
    Err(objects)
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub use mac::run;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod mac {
    use super::*;
    use std::collections::HashMap;
    use std::ffi::{c_char, c_int, c_void, CString};
    use std::os::unix::ffi::OsStringExt;
    use std::sync::OnceLock;

    unsafe extern "C" {
        fn mmap(at: *mut c_void, size: usize, access: c_int, flags: c_int, file: c_int, offset: i64) -> *mut c_void;
        fn mprotect(at: *mut c_void, size: usize, access: c_int) -> c_int;
        fn sys_icache_invalidate(at: *mut c_void, size: usize);
        fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
    }
    const READ: c_int = 1;
    const WRITE: c_int = 2;
    const RUN: c_int = 4;
    /// `MAP_PRIVATE | MAP_ANON`.
    const PRIVATE: c_int = 0x1002;
    const RTLD_DEFAULT: *mut c_void = -2isize as *mut c_void;
    const PAGE: usize = 1 << 14;
    const STUB: usize = 16;

    pub fn run(objects: Vec<Vec<u8>>, args: &[OsString]) -> Result<Infallible, Vec<Vec<u8>>> {
        // The names of the symbols stay where they are in the objects.
        let objects: &'static Vec<Vec<u8>> = Box::leak(Box::new(objects));
        let Some(main) = load(objects) else { return Err(objects.clone()) };
        let texts = std::iter::once(OsString::from("program")).chain(args.iter().cloned());
        // An argument of a process has no zero byte.
        let mut argv: Vec<*const c_char> = texts.map(|a| CString::new(a.into_vec()).unwrap_or_default().into_raw().cast_const()).collect();
        let count = argv.len() as c_int;
        argv.push(std::ptr::null());
        // SAFETY: `main` is the address of a C function of this type, in memory that can run. One
        // without parameters ignores them.
        let main: extern "C" fn(c_int, *const *const c_char) -> c_int = unsafe { std::mem::transmute(main) };
        std::process::exit(main(count, argv.leak().as_ptr()))
    }

    // ------------------------------------------------------------ the form of a part (Mach-O)

    /// The number of `N` bytes at this place. `None` behind the end, so a damaged part is refused.
    fn number<const N: usize>(bytes: &[u8], at: usize) -> Option<u64> {
        let from = bytes.get(at..at.checked_add(N)?)?;
        let mut all = [0; 8];
        all[..N].copy_from_slice(from);
        Some(u64::from_le_bytes(all))
    }

    fn u32_at(bytes: &[u8], at: usize) -> Option<usize> {
        number::<4>(bytes, at).map(|n| n as usize)
    }

    struct Section {
        /// The address inside the part.
        start: u64,
        size: usize,
        /// `None` for one that the program does not need, such as the tables for a debugger.
        place: Option<Place>,
        /// Where its bytes are in the part. `None` for zeros.
        bytes: Option<usize>,
        relocations: usize,
        count: usize,
    }

    struct Place {
        /// In the code, or else in the variables.
        is_code: bool,
        offset: usize,
    }

    struct Symbol {
        /// Where the name begins in the part. It ends with a zero byte.
        name: usize,
        is_global: bool,
        /// The section, from 0, and the address inside the part. `None` for a symbol of another
        /// part.
        at: Option<(usize, u64)>,
    }

    struct Part {
        bytes: &'static [u8],
        sections: Vec<Section>,
        symbols: Vec<Symbol>,
    }

    fn name_at(bytes: &'static [u8], at: usize) -> Option<&'static [u8]> {
        let rest = bytes.get(at..)?;
        Some(&rest[..rest.iter().position(|b| *b == 0)?])
    }

    /// Reads one part. `sizes` is how much code and how many variables all parts before it have.
    fn read(bytes: &'static [u8], sizes: &mut [usize; 2]) -> Option<Part> {
        // The magic number and the processor.
        if u32_at(bytes, 0)? != 0xfeed_facf || u32_at(bytes, 4)? != 0x0100_000c {
            return None;
        }
        let mut part = Part { bytes, sections: vec![], symbols: vec![] };
        let mut at = 32;
        for _ in 0..u32_at(bytes, 16)? {
            match u32_at(bytes, at)? {
                // LC_SEGMENT_64
                0x19 => {
                    for i in 0..u32_at(bytes, at + 64)? {
                        part.sections.push(section(bytes, at + 72 + i * 80, sizes)?);
                    }
                }
                // LC_SYMTAB
                0x2 => {
                    let (symbols, count, names) = (u32_at(bytes, at + 8)?, u32_at(bytes, at + 12)?, u32_at(bytes, at + 16)?);
                    for i in 0..count {
                        part.symbols.push(symbol(bytes, symbols + i * 16, names)?);
                    }
                }
                _ => {}
            }
            at += u32_at(bytes, at + 4)?;
        }
        Some(part)
    }

    fn section(bytes: &[u8], at: usize, sizes: &mut [usize; 2]) -> Option<Section> {
        let segment = bytes.get(at + 16..at + 32)?;
        let size = number::<8>(bytes, at + 40)? as usize;
        let align = 1usize.checked_shl(u32_at(bytes, at + 52)? as u32)?;
        // Only the tables for a debugger and for exceptions, which C does not have.
        let is_needed = !segment.starts_with(b"__DWARF\0") && !segment.starts_with(b"__LD\0") && !bytes[at..].starts_with(b"__eh_frame\0");
        let is_code = segment.starts_with(b"__TEXT\0");
        let is_zeros = match u32_at(bytes, at + 64)? & 0xff {
            // Zeros.
            1 => true,
            // Plain bytes, texts and numbers.
            0 | 2 | 3 | 4 | 0xe => false,
            _ if !is_needed => false,
            // For example a function that must run before `main`.
            _ => return None,
        };
        if !is_code && is_needed && !segment.starts_with(b"__DATA\0") || align > PAGE {
            return None;
        }
        let place = is_needed.then(|| {
            let end = &mut sizes[if is_code { 0 } else { 1 }];
            let offset = end.next_multiple_of(align);
            *end = offset + size;
            Place { is_code, offset }
        });
        Some(Section {
            start: number::<8>(bytes, at + 32)?,
            size,
            place,
            bytes: if is_zeros { None } else { Some(u32_at(bytes, at + 48)?) },
            relocations: u32_at(bytes, at + 56)?,
            count: u32_at(bytes, at + 60)?,
        })
    }

    fn symbol(bytes: &[u8], at: usize, names: usize) -> Option<Symbol> {
        let (kind, section) = (number::<1>(bytes, at + 4)?, number::<1>(bytes, at + 5)? as usize);
        let value = number::<8>(bytes, at + 8)?;
        let place = match kind & 0x0e {
            0x0e => Some((section.checked_sub(1)?, value)),
            // Of another part. With a value, it would be a variable that several parts share.
            0 if value == 0 => None,
            _ => return None,
        };
        Some(Symbol { name: names + u32_at(bytes, at)?, is_global: kind & 1 != 0, at: place })
    }

    // ------------------------------------------------------------ addresses

    /// Where all parts are in memory.
    struct Memory {
        code: usize,
        stubs: usize,
        data: usize,
    }

    impl Memory {
        fn section(&self, s: &Section) -> Option<usize> {
            let place = s.place.as_ref()?;
            Some(if place.is_code { self.code } else { self.data } + place.offset)
        }

        fn symbol(&self, part: &Part, s: &Symbol) -> Option<usize> {
            let (section, value) = s.at?;
            let section = part.sections.get(section)?;
            Some(self.section(section)? + value.checked_sub(section.start)? as usize)
        }
    }

    /// The address of `main`, when everything is in its place.
    fn load(objects: &'static [Vec<u8>]) -> Option<usize> {
        let mut sizes = [0; 2];
        let parts = objects.iter().map(|o| read(o, &mut sizes)).collect::<Option<Vec<Part>>>()?;
        let wanted: usize = parts.iter().map(|p| p.symbols.iter().filter(|s| s.at.is_none()).count()).sum();
        let stubs = sizes[0].next_multiple_of(STUB);
        let run_size = (stubs + wanted * STUB).next_multiple_of(PAGE);
        // SAFETY: new memory at a place that the system chooses.
        let block = unsafe { mmap(std::ptr::null_mut(), run_size + sizes[1] + PAGE, READ | WRITE, PRIVATE, -1, 0) };
        if block as isize == -1 {
            return None;
        }
        let memory = Memory { code: block as usize, stubs: block as usize + stubs, data: block as usize + run_size };

        let mut global: HashMap<&[u8], usize> = HashMap::new();
        for part in &parts {
            for s in part.symbols.iter().filter(|s| s.is_global && s.at.is_some()) {
                if global.insert(name_at(part.bytes, s.name)?, memory.symbol(part, s)?).is_some() {
                    return None;
                }
            }
        }
        // Each symbol of another part gets a stub. Most of them are close, and then only its
        // address is used, by code that reads the address from a table.
        let mut stub_of: HashMap<&[u8], usize> = HashMap::new();
        for part in &parts {
            // The address of each symbol, and its stub if it has one.
            let mut addresses = Vec::with_capacity(part.symbols.len());
            for s in &part.symbols {
                if s.at.is_some() {
                    // 0 for one in a section that is not here.
                    addresses.push((memory.symbol(part, s).unwrap_or(0), 0));
                    continue;
                }
                let name = name_at(part.bytes, s.name)?;
                let next = memory.stubs + stub_of.len() * STUB;
                let address = match global.get(name) {
                    Some(address) => *address,
                    None => outside(name)?,
                };
                let stub = *stub_of.entry(name).or_insert(next);
                if stub == next {
                    // ldr x16, #8; br x16; the address
                    // SAFETY: inside the block, which has room for one stub for each symbol.
                    unsafe { (stub as *mut [u64; 2]).write([0xd61f_0200_5800_0050, address as u64]) };
                }
                addresses.push((address, stub));
            }
            place(part, &memory, &addresses)?;
        }
        let main = *global.get(&b"_main"[..])?;
        remember_functions(&parts, &memory)?;
        // SAFETY: the first part of the block, which nothing writes any more.
        unsafe {
            if mprotect(block, run_size, READ | RUN) != 0 {
                return None;
            }
            sys_icache_invalidate(block, run_size);
        }
        Some(main)
    }

    /// A function of the C library.
    fn outside(name: &[u8]) -> Option<usize> {
        // C names have an underscore in front.
        let name = name.strip_prefix(b"_")?;
        if name == b"dladdr" {
            return Some(find_symbol as *const () as usize);
        }
        // SAFETY: `name` ends with a zero byte.
        let found = unsafe { dlsym(RTLD_DEFAULT, CString::new(name).ok()?.as_ptr()) };
        (!found.is_null()).then_some(found as usize)
    }

    /// Copies the sections of a part and writes the addresses into them.
    fn place(part: &Part, memory: &Memory, addresses: &[(usize, usize)]) -> Option<()> {
        for section in &part.sections {
            let Some(to) = memory.section(section) else { continue };
            if let Some(from) = section.bytes {
                let bytes = part.bytes.get(from..from.checked_add(section.size)?)?;
                // SAFETY: `read` counted the size of each section for the block.
                unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), to as *mut u8, bytes.len()) };
            }
            let mut added = 0i64;
            for i in 0..section.count {
                let at = section.relocations + i * 8;
                let (offset, info) = (u32_at(part.bytes, at)?, u32_at(part.bytes, at + 4)?);
                let (which, is_symbol, length, kind) = (info & 0xff_ffff, info >> 27 & 1 == 1, info >> 25 & 3, info >> 28);
                if offset + (1 << length) > section.size {
                    return None;
                }
                let here = to + offset;
                if kind == 10 {
                    // A number that belongs to the next one. It has 24 bits and a sign.
                    added = ((which as i64) << 40) >> 40;
                    continue;
                }
                if kind == 0 {
                    // The whole address.
                    if length != 3 {
                        return None;
                    }
                    let base = if is_symbol {
                        addresses.get(which)?.0
                    } else {
                        let other = part.sections.get(which.checked_sub(1)?)?;
                        memory.section(other)?.wrapping_sub(other.start as usize)
                    };
                    if base == 0 {
                        return None;
                    }
                    // SAFETY: inside the section, checked above.
                    unsafe {
                        let slot = here as *mut u64;
                        slot.write_unaligned(slot.read_unaligned().wrapping_add(base as u64));
                    }
                    continue;
                }
                if !is_symbol || length != 2 || offset % 4 != 0 {
                    return None;
                }
                let (address, stub) = *addresses.get(which)?;
                if address == 0 {
                    return None;
                }
                let target = address.wrapping_add(std::mem::take(&mut added) as usize);
                // SAFETY: an instruction inside the section, checked above.
                let code = unsafe { (here as *mut u32).read() };
                let new = match kind {
                    2 => branch(code, here, target).or_else(|| if stub == 0 { None } else { branch(code, here, stub) })?,
                    3 => page(code, here, target)?,
                    4 => page_offset(code, target)?,
                    // From a table of addresses. The second half of the stub is one.
                    5 if stub != 0 => page(code, here, stub + 8)?,
                    6 if stub != 0 => page_offset(code, stub + 8)?,
                    _ => return None,
                };
                // SAFETY: as above.
                unsafe { (here as *mut u32).write(new) };
            }
        }
        Some(())
    }

    /// `bl` or `b` to `target`, if it reaches so far.
    fn branch(code: u32, here: usize, target: usize) -> Option<u32> {
        let distance = target.wrapping_sub(here) as i64;
        (distance % 4 == 0 && (-(1 << 27)..1 << 27).contains(&distance)).then(|| code & 0xfc00_0000 | (distance >> 2) as u32 & 0x03ff_ffff)
    }

    /// `adrp`: the page of `target`, 4 KB for the processor.
    fn page(code: u32, here: usize, target: usize) -> Option<u32> {
        let pages = (target >> 12) as i64 - (here >> 12) as i64;
        let is_adrp = code & 0x9f00_0000 == 0x9000_0000;
        (is_adrp && (-(1 << 20)..1 << 20).contains(&pages)).then(|| code & 0x9f00_001f | (pages as u32 & 3) << 29 | (pages as u32 >> 2 & 0x7_ffff) << 5)
    }

    /// `add`, or a load or store: the place of `target` in its page.
    fn page_offset(code: u32, target: usize) -> Option<u32> {
        let is_memory = code & 0x3b00_0000 == 0x3900_0000;
        let is_add = code & 0x7fc0_0000 == 0x1100_0000;
        // A load counts in units of its size.
        let shift = match (is_memory, code >> 30) {
            (true, 0) if code & 0x0480_0000 == 0x0480_0000 => 4,
            (true, size) => size,
            _ => 0,
        };
        let offset = (target & 0xfff) as u32;
        ((is_memory || is_add) && offset % (1 << shift) == 0).then(|| code & !(0xfff << 10) | offset >> shift << 10)
    }

    // ------------------------------------------------------------ names of functions

    struct Function {
        start: usize,
        name: *const c_char,
    }

    struct Functions {
        /// In the order of their addresses.
        all: Vec<Function>,
        end: usize,
    }

    // SAFETY: the names point into the parts, which are never freed or changed.
    unsafe impl Send for Functions {}
    unsafe impl Sync for Functions {}

    static FUNCTIONS: OnceLock<Functions> = OnceLock::new();

    fn remember_functions(parts: &[Part], memory: &Memory) -> Option<()> {
        let mut all = vec![];
        for part in parts {
            for s in &part.symbols {
                // `l_.str` and `ltmp0` are names of the assembler and not of a function.
                if !part.bytes.get(s.name)?.eq(&b'_') {
                    continue;
                }
                let address = memory.symbol(part, s).filter(|a| (memory.code..memory.stubs).contains(a));
                if let Some(start) = address {
                    all.push(Function { start, name: part.bytes[s.name + 1..].as_ptr().cast() });
                }
            }
        }
        all.sort_unstable_by_key(|f| f.start);
        FUNCTIONS.set(Functions { all, end: memory.stubs }).ok()
    }

    /// `Dl_info` of C.
    #[repr(C)]
    struct Info {
        file: *const c_char,
        base: *const c_void,
        name: *const c_char,
        start: *const c_void,
    }

    /// `dladdr` for the loaded program.
    extern "C" fn find_symbol(address: *const c_void, info: *mut Info) -> c_int {
        let address = address as usize;
        let Some(functions) = FUNCTIONS.get().filter(|f| address < f.end) else { return 0 };
        let Some(i) = functions.all.partition_point(|f| f.start <= address).checked_sub(1) else { return 0 };
        let f = &functions.all[i];
        // SAFETY: the runtime gives the address of an `Info`.
        unsafe { info.write(Info { file: c"".as_ptr(), base: std::ptr::null(), name: f.name, start: f.start as *const c_void }) };
        1
    }
}
