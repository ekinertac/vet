// Puts the finished parts of a quick build into the memory of this process and runs them.
// It does the work of a linker and of the system's loader, for the few forms that Clang
// writes for a Vet program on Apple Silicon.
//
// Called by: `quick.rs`, which explains why. Depends on: the C library, `parallel.rs`.
//
// A block is the memory of some parts, with their addresses inside the block:
//   code of all parts, and a stub for each name that they want | constants | variables
// Only the first can be run, and only the last can be written. No memory is ever both.
//
// A large program has most of its parts in one block that is made once and kept in a file, the
// image. `Block::read` brings it back, and each later start links only the parts that are
// new since then into a second block. So a start does not depend on the size of the program, except
// for the time to read the file.
//
// How no old part can run:
// - Everything that a part wants from another one goes through a place in the constants, and the
//   file has nothing in it. `connect` fills all of them at each start, and only with symbols of
//   parts that the program has now. From the same addresses it writes the direct calls.
// - A part that wants something in another way is refused.
//
// Constraints:
// - Everything that is not known here is refused before the program runs: a kind of section, a
//   kind of address, a symbol that nobody has, a symbol that two parts have. The caller then uses
//   the linker. So a new Clang or a sanitizer makes `vet run` slower, but never wrong.
// - A call reaches 128 MB, and a stub is in the same block. So that is the most code of a block.
// - An image has pointers into itself, so it is right at one address only (`IMAGE_PLACE`). The system
//   can refuse this address, and then there is no image. It never takes the place of other memory.
// - The addresses of the C library are others after each start of the computer, and that of
//   `find_symbol` in each process. They are names that a part wants, like all others.
// - The runtime finds the function of an address with `dladdr`, for the report R006. The system
//   does not know this code, so the program gets `find_symbol` in its place. It runs
//   in a signal handler: it takes no memory and no lock.
// - The program ends this process, and nothing of it is freed. Its `main` returns the exit code.

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub use mac::{connect, run, Block, IMAGE_PLACE};

/// Elsewhere the linker does everything.
#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
pub use other::{run, Block, IMAGE_PLACE};

#[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
mod other {
    pub const IMAGE_PLACE: usize = 0;

    /// There is none.
    pub enum Block {}

    impl Block {
        pub fn link(_: &[(u128, &[u8])], _: usize) -> Option<Block> {
            None
        }

        pub fn read(_: &std::fs::File, _: usize) -> Option<Block> {
            None
        }

        pub fn as_image(&self) -> Option<(Vec<u8>, &[u8], &[u8])> {
            match *self {}
        }

        pub fn keys(&self) -> std::vec::IntoIter<u128> {
            match *self {}
        }
    }

    pub fn run(_: Vec<Block>, _: impl Fn(u128) -> bool, _: &[std::ffi::OsString]) -> Option<std::convert::Infallible> {
        None
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod mac {
    use crate::parallel;
    use std::collections::HashMap;
    use std::convert::Infallible;
    use std::ffi::{c_char, c_int, c_void, CString, OsString};
    use std::fs::File;
    use std::hash::{DefaultHasher, Hasher};
    use std::ops::Range;
    use std::os::unix::ffi::OsStringExt;
    use std::os::unix::fs::FileExt;
    use std::sync::atomic::{AtomicPtr, Ordering};
    use std::sync::Mutex;

    unsafe extern "C" {
        fn mmap(at: *mut c_void, size: usize, access: c_int, flags: c_int, file: c_int, offset: i64) -> *mut c_void;
        fn munmap(at: *mut c_void, size: usize) -> c_int;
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
    const SLOT: usize = 8;
    /// Far from everything that the system puts somewhere by itself.
    pub const IMAGE_PLACE: usize = 0x1000_0000_0000;

    /// Runs the program of these blocks and does not return. `None` if it cannot. See `connect`.
    pub fn run(blocks: Vec<Block>, is_used: impl Fn(u128) -> bool, args: &[OsString]) -> Option<Infallible> {
        let main = connect(blocks, is_used)?;
        // SAFETY: `main` is the address of a C function of this type, in memory that can run. One
        // without parameters ignores them.
        let main: extern "C" fn(c_int, *const *const c_char) -> c_int = unsafe { std::mem::transmute(main) };
        let texts = std::iter::once(OsString::from("program")).chain(args.iter().cloned());
        // An argument of a process has no zero byte.
        let mut argv: Vec<*const c_char> = texts.map(|a| CString::new(a.into_vec()).unwrap_or_default().into_raw().cast_const()).collect();
        let count = argv.len() as c_int;
        argv.push(std::ptr::null());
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

    /// The three regions of a block.
    #[derive(Clone, Copy, PartialEq)]
    enum Region {
        Code,
        Constants,
        Variables,
    }

    struct Section {
        /// The address inside the part.
        start: u64,
        size: usize,
        /// The region and the place in it. `None` for a section that the program does not need.
        place: Option<(Region, usize)>,
        /// Where its bytes are in the part. `None` for zeros.
        bytes: Option<usize>,
        relocations: usize,
        count: usize,
    }

    struct Symbol {
        /// Where the name begins in the part. It ends with a zero byte.
        name: usize,
        is_global: bool,
        /// The section, from 0, and the address inside the part. `None` for a symbol of another
        /// part.
        at: Option<(usize, u64)>,
    }

    struct Part<'o> {
        bytes: &'o [u8],
        sections: Vec<Section>,
        symbols: Vec<Symbol>,
    }

    impl<'o> Part<'o> {
        /// `sizes` is how much all parts before this one have in each region.
        fn read(bytes: &'o [u8], sizes: &mut [usize; 3]) -> Option<Part<'o>> {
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

        fn name(&self, s: &Symbol) -> Option<&'o [u8]> {
            let rest = self.bytes.get(s.name..)?;
            Some(&rest[..rest.iter().position(|b| *b == 0)?])
        }
    }

    fn section(bytes: &[u8], at: usize, sizes: &mut [usize; 3]) -> Option<Section> {
        let segment = bytes.get(at + 16..at + 32)?;
        let size = number::<8>(bytes, at + 40)? as usize;
        let align = 1usize.checked_shl(u32_at(bytes, at + 52)? as u32)?;
        let flags = u32_at(bytes, at + 64)?;
        let region = match segment {
            // Only a table for the linker, about exceptions, which C does not have.
            s if s.starts_with(b"__LD\0") => None,
            s if s.starts_with(b"__DATA\0") => Some(Region::Variables),
            // The two bits for a section with instructions.
            s if s.starts_with(b"__TEXT\0") => Some(if flags & 0x8000_0400 != 0 { Region::Code } else { Region::Constants }),
            _ => return None,
        };
        let is_zeros = match flags & 0xff {
            // Zeros.
            1 => true,
            // Plain bytes, texts, and numbers of 16 bytes.
            0 | 2 | 0xe => false,
            // For example a function that must run before `main`.
            _ => return None,
        };
        if align > 16 {
            return None;
        }
        let place = region.map(|region| {
            let end = &mut sizes[region as usize];
            let offset = end.next_multiple_of(align);
            *end = offset + size;
            (region, offset)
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

    // ------------------------------------------------------------ what a block knows

    /// Lists of numbers of 32 bits behind each other, because they go to a file as they are. Each
    /// place is a distance from the start of the block. A name is its place in `names`.
    struct Tables {
        words: Vec<u32>,
        /// Where each list ends. The names are the last one.
        ends: [usize; LISTS],
    }

    const LISTS: usize = 8;

    /// No symbol.
    const NONE: u32 = u32::MAX;

    impl Tables {
        fn list<const N: usize>(&self, i: usize) -> &[[u32; N]] {
            let from = if i == 0 { 0 } else { self.ends[i - 1] };
            self.words[from..self.ends[i]].as_chunks().0
        }

        /// The key of each part.
        fn keys(&self) -> impl Iterator<Item = u128> + '_ {
            self.list::<4>(0).iter().map(|k| k.iter().rev().fold(0, |all, n| all << 32 | u128::from(*n)))
        }

        /// What a part gives to others, in the order of the hashes: the two halves of the hash
        /// of the name, the place, the part, the name.
        fn symbols(&self) -> &[[u32; 5]] {
            self.list(1)
        }

        /// What a part wants from others: the name, and the symbol of this block that has it.
        fn wanted(&self) -> &[[u32; 2]] {
            self.list(2)
        }

        /// A part, and the number of something that it wants.
        fn uses(&self) -> &[[u32; 2]] {
            self.list(3)
        }

        /// The place for an address, and the number of what is wanted there.
        fn fills(&self) -> &[[u32; 2]] {
            self.list(4)
        }

        /// The place of each call to another part, and the number of what is wanted there.
        fn calls(&self) -> &[[u32; 2]] {
            self.list(5)
        }

        /// The place and the name of each function, in the order of the places.
        fn functions(&self) -> &[[u32; 2]] {
            self.list(6)
        }

        fn name(&self, at: u32) -> &[u8] {
            let all = &bytes_of(self.list::<1>(7).as_flattened())[at as usize..];
            &all[..all.iter().position(|b| *b == 0).expect("each name ends with one")]
        }
    }

    fn bytes_of(words: &[u32]) -> &[u8] {
        // SAFETY: each byte of a number is a byte.
        unsafe { std::slice::from_raw_parts(words.as_ptr().cast(), words.len() * 4) }
    }

    fn hash(name: &[u8]) -> u64 {
        let mut h = DefaultHasher::new();
        h.write(name);
        h.finish()
    }

    fn halves(n: u64) -> [u32; 2] {
        [n as u32, (n >> 32) as u32]
    }

    fn whole([low, high, ..]: [u32; 5]) -> u64 {
        u64::from(high) << 32 | u64::from(low)
    }

    pub struct Block {
        at: usize,
        /// Where the constants and the variables begin, and where all ends.
        constants: usize,
        variables: usize,
        end: usize,
        /// Whether it is where somebody wanted it, so that a file can have it.
        is_in_place: bool,
        tables: Tables,
    }

    impl Drop for Block {
        fn drop(&mut self) {
            // SAFETY: `reserve` made exactly this memory, and only this value knows it. `connect`
            // never drops a block whose code can run.
            unsafe { munmap(self.at as *mut c_void, self.end + PAGE) };
        }
    }

    /// New memory with zeros, at the address `wanted` if that is free and not 0.
    fn reserve(wanted: usize, size: usize) -> Option<usize> {
        // SAFETY: the system never gives memory that somebody has, because `wanted` is only a wish.
        let at = unsafe { mmap(wanted as *mut c_void, size + PAGE, READ | WRITE, PRIVATE, -1, 0) };
        (at as isize != -1).then_some(at as usize)
    }

    // ------------------------------------------------------------ parts into a block

    /// The lists of `Tables` while they grow.
    #[derive(Default)]
    struct Growing<'o> {
        /// Everything that a part wants, once.
        wanted: HashMap<&'o [u8], u32>,
        uses: Vec<[u32; 2]>,
        fills: Vec<[u32; 2]>,
        calls: Vec<[u32; 2]>,
    }

    /// Where a symbol of a part is.
    #[derive(Clone, Copy)]
    enum Target {
        /// In this part, at this address.
        Here(usize),
        /// The number of what is wanted.
        Elsewhere(u32),
        /// In a section that is not in the memory.
        Nowhere,
    }

    impl Block {
        /// Puts parts into memory, each with its key. `None` if the linker must do it.
        pub fn link(objects: &[(u128, &[u8])], wanted_at: usize) -> Option<Block> {
            let mut sizes = [0; 3];
            let parts = objects.iter().map(|(_, o)| Part::read(o, &mut sizes)).collect::<Option<Vec<Part>>>()?;
            let mut growing = Growing::default();
            for (number, part) in parts.iter().enumerate() {
                for s in part.symbols.iter().filter(|s| s.at.is_none()) {
                    let next = growing.wanted.len() as u32;
                    let wanted = *growing.wanted.entry(part.name(s)?).or_insert(next);
                    growing.uses.push([number as u32, wanted]);
                }
            }
            let count = growing.wanted.len();
            let stubs = sizes[0].next_multiple_of(STUB);
            let constants = (stubs + count * STUB).next_multiple_of(PAGE);
            let slots = constants + sizes[1].next_multiple_of(SLOT);
            let variables = (slots + count * SLOT).next_multiple_of(PAGE);
            let end = (variables + sizes[2]).next_multiple_of(PAGE);
            if end > u32::MAX as usize {
                return None;
            }
            let at = reserve(wanted_at, end)?;
            let mut block = Block { at, constants, variables, end, is_in_place: at == wanted_at, tables: Tables { words: vec![], ends: [0; LISTS] } };
            for i in 0..count {
                let (stub, slot) = (at + stubs + i * STUB, at + slots + i * SLOT);
                // adrp x16; ldr x16, [x16]; br x16
                let code = [page(0x9000_0010, stub, slot)?, page_offset(0xf940_0210, slot)?, 0xd61f_0200, 0];
                // SAFETY: inside the block, which has room for one stub for each name.
                unsafe { (stub as *mut [u32; 4]).write(code) };
                growing.fills.push([(slots + i * SLOT) as u32, i as u32]);
            }
            let of_wanted = |i: u32| (at + stubs + i as usize * STUB, at + slots + i as usize * SLOT);

            let mut names: Vec<u8> = vec![];
            let mut symbols: Vec<([u32; 5], &[u8])> = vec![];
            let mut functions = vec![];
            for (number, part) in parts.iter().enumerate() {
                let mut targets = Vec::with_capacity(part.symbols.len());
                for s in &part.symbols {
                    let name = part.name(s)?;
                    let Some(place) = s.at else {
                        targets.push(Target::Elsewhere(growing.wanted[name]));
                        continue;
                    };
                    let Some(address) = block.address(part, place) else {
                        if s.is_global {
                            return None;
                        }
                        targets.push(Target::Nowhere);
                        continue;
                    };
                    targets.push(Target::Here(address));
                    // `l_.str` and `ltmp0` are names of the assembler and not of a function.
                    let is_function = name.starts_with(b"_") && address < at + stubs;
                    if s.is_global || is_function {
                        let (place, text) = ((address - at) as u32, names.len() as u32);
                        names.extend(name);
                        names.push(0);
                        if s.is_global {
                            let [low, high] = halves(hash(name));
                            symbols.push(([low, high, place, number as u32, text], name));
                        }
                        if is_function {
                            functions.push([place, text]);
                        }
                    }
                }
                block.place(part, &targets, &of_wanted, &mut growing)?;
            }
            functions.sort_unstable();
            symbols.sort_unstable_by_key(|(s, _)| whole(*s));
            let mut by_name = HashMap::with_capacity(symbols.len());
            for (i, (_, name)) in symbols.iter().enumerate() {
                // Two names with the same hash would call the wrong function.
                if by_name.insert(*name, i as u32).is_some() {
                    return None;
                }
            }
            let mut in_order: Vec<(u32, &[u8])> = growing.wanted.iter().map(|(name, i)| (*i, *name)).collect();
            in_order.sort_unstable();
            let mut wanted = Vec::with_capacity(count);
            for (_, name) in in_order {
                wanted.push([names.len() as u32, by_name.get(name).copied().unwrap_or(NONE)]);
                names.extend(name);
                names.push(0);
            }
            u32::try_from(names.len()).ok()?;
            names.resize(names.len().next_multiple_of(4), 0);

            let keys: Vec<[u32; 4]> = objects.iter().map(|(key, _)| [0, 32, 64, 96].map(|half| (key >> half) as u32)).collect();
            let symbols: Vec<[u32; 5]> = symbols.into_iter().map(|(s, _)| s).collect();
            let names: Vec<u32> = names.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b)).collect();
            let lists = [keys.as_flattened(), symbols.as_flattened(), wanted.as_flattened(), growing.uses.as_flattened(), growing.fills.as_flattened(), growing.calls.as_flattened(), functions.as_flattened(), &names];
            let mut end = 0;
            block.tables = Tables { ends: lists.map(|list| { end += list.len(); end }), words: lists.concat() };
            Some(block)
        }

        fn section(&self, s: &Section) -> Option<usize> {
            let (region, offset) = s.place?;
            Some(self.at + offset + match region {
                Region::Code => 0,
                Region::Constants => self.constants,
                Region::Variables => self.variables,
            })
        }

        fn address(&self, part: &Part, (section, value): (usize, u64)) -> Option<usize> {
            let section = part.sections.get(section)?;
            Some(self.section(section)? + value.checked_sub(section.start)? as usize)
        }

        /// Copies the sections of a part and writes the addresses into them. `of_wanted` gives the
        /// stub and the slot.
        fn place(&self, part: &Part, targets: &[Target], of_wanted: &impl Fn(u32) -> (usize, usize), growing: &mut Growing) -> Option<()> {
            for section in &part.sections {
                let Some(to) = self.section(section) else { continue };
                if let Some(from) = section.bytes {
                    let bytes = part.bytes.get(from..from.checked_add(section.size)?)?;
                    // SAFETY: `Part::read` counted the size of each section for the block.
                    unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), to as *mut u8, bytes.len()) };
                }
                let mut added = 0;
                for i in 0..section.count {
                    let at = section.relocations + i * 8;
                    let (offset, info) = (u32_at(part.bytes, at)?, u32_at(part.bytes, at + 4)?);
                    let (which, is_symbol, length, kind) = (info & 0xff_ffff, info >> 27 & 1 == 1, info >> 25 & 3, info >> 28);
                    if offset + (1 << length) > section.size {
                        return None;
                    }
                    let here = to + offset;
                    // A number for the address of the next one: 24 bits, and the first is the sign.
                    // Only the runtime has it, for a place inside a variable.
                    if kind == 10 && which < 1 << 23 {
                        added = which;
                        continue;
                    }
                    if !is_symbol || offset % 4 != 0 {
                        return None;
                    }
                    let target = *targets.get(which)?;
                    if kind == 0 {
                        // The whole address, in a variable. A number there would be added to it.
                        let slot = here as *mut u64;
                        // SAFETY: inside the section, checked above.
                        if length != 3 || added != 0 || unsafe { slot.read_unaligned() } != 0 {
                            return None;
                        }
                        match target {
                            // SAFETY: as above.
                            Target::Here(address) => unsafe { slot.write_unaligned(address as u64) },
                            Target::Elsewhere(wanted) => growing.fills.push([(here - self.at) as u32, wanted]),
                            Target::Nowhere => return None,
                        }
                        continue;
                    }
                    if length != 2 {
                        return None;
                    }
                    // SAFETY: an instruction inside the section, checked above.
                    let code = unsafe { (here as *mut u32).read() };
                    let number = std::mem::take(&mut added);
                    let new = match (kind, target) {
                        (2, Target::Here(address)) => branch(code, here, address + number)?,
                        (3, Target::Here(address)) => page(code, here, address + number)?,
                        (4, Target::Here(address)) => page_offset(code, address + number)?,
                        (2, Target::Elsewhere(wanted)) if number == 0 => {
                            growing.calls.push([(here - self.at) as u32, wanted]);
                            branch(code, here, of_wanted(wanted).0)?
                        }
                        // From a table of addresses.
                        (5, Target::Elsewhere(wanted)) if number == 0 => page(code, here, of_wanted(wanted).1)?,
                        (6, Target::Elsewhere(wanted)) if number == 0 => page_offset(code, of_wanted(wanted).1)?,
                        _ => return None,
                    };
                    // SAFETY: as above.
                    unsafe { (here as *mut u32).write(new) };
                }
            }
            Some(())
        }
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
        // 16 bytes at once. Vet has no such value.
        if is_memory && code & 0x0480_0000 == 0x0480_0000 {
            return None;
        }
        // A load counts in units of its size.
        let shift = if is_memory { code >> 30 } else { 0 };
        let offset = (target & 0xfff) as u32;
        ((is_memory || is_add) && offset % (1 << shift) == 0).then(|| code & !(0xfff << 10) | offset >> shift << 10)
    }

    // ------------------------------------------------------------ the image

    /// So many bytes have one check value, and a thread reads them in one step.
    const PIECE: usize = 1 << 20;
    /// The numbers at the start of the file: the place of the block, its regions, and the lists.
    const HEAD: usize = 4 + LISTS;

    /// For damage by accident: a power failure, a bad disk. About 10 GB each second.
    fn check_value(number: usize, piece: &[u8]) -> u64 {
        let mut all = [number as u64, piece.len() as u64, 3, 4];
        let (rows, rest) = piece.as_chunks::<32>();
        let mut last = [0; 32];
        last[..rest.len()].copy_from_slice(rest);
        for row in rows.iter().chain([&last]) {
            for (sum, bytes) in all.iter_mut().zip(row.as_chunks().0) {
                // Each step can be undone, so two pieces with one difference never meet again.
                *sum = (*sum ^ u64::from_le_bytes(*bytes)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
            }
        }
        all.into_iter().fold(0, |sum, n| (sum ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29))
    }

    /// Fills `to` from the file. False if a piece is not as it was.
    fn read_pieces(file: &File, from: usize, to: &mut [u8], checks: &[u64], jobs: usize) -> bool {
        let pieces: Vec<Mutex<&mut [u8]>> = to.chunks_mut(PIECE).map(Mutex::new).collect();
        parallel::map(jobs, pieces.len(), |i| {
            let mut piece = pieces[i].lock().expect("nobody had it before");
            file.read_exact_at(&mut piece, (from + i * PIECE) as u64).is_ok() && check_value(i, &piece) == checks[i]
        }).into_iter().all(|is_right| is_right)
    }

    impl Block {
        /// What the file must have, in three pieces. `None` if the block is not at the address
        /// that `link` was asked for. Only before `connect`.
        pub fn as_image(&self) -> Option<(Vec<u8>, &[u8], &[u8])> {
            if !self.is_in_place {
                return None;
            }
            let tables = bytes_of(&self.tables.words);
            // SAFETY: `reserve` gave at least so much, and nobody writes to it now.
            let memory = unsafe { std::slice::from_raw_parts(self.at as *const u8, self.end) };
            let mut head: Vec<u64> = [self.at, self.constants, self.variables, self.end].iter().chain(&self.tables.ends).map(|n| *n as u64).collect();
            for bytes in [tables, memory] {
                head.extend(bytes.chunks(PIECE).enumerate().map(|(i, piece)| check_value(i, piece)));
            }
            let mut head: Vec<u8> = head.into_iter().flat_map(u64::to_le_bytes).collect();
            head.extend(check_value(0, &head).to_le_bytes());
            Some((head, tables, memory))
        }

        /// The block of an image. `None` if anything is wrong, or if its address is not free.
        pub fn read(file: &File, jobs: usize) -> Option<Block> {
            let mut start = [0; HEAD * 8];
            file.read_exact_at(&mut start, 0).ok()?;
            let numbers = |bytes: &[u8]| -> Vec<u64> { bytes.as_chunks().0.iter().map(|b| u64::from_le_bytes(*b)).collect() };
            let n: Vec<usize> = numbers(&start).into_iter().map(|n| n as usize).collect();
            let (at, constants, variables, end) = (n[0], n[1], n[2], n[3]);
            let ends: [usize; LISTS] = n[4..].try_into().ok()?;
            // A damaged number must not ask for much memory.
            let size = file.metadata().ok()?.len() as usize;
            let words = ends[LISTS - 1];
            if words.checked_mul(4)?.checked_add(end)? > size {
                return None;
            }
            let pieces = (words * 4).div_ceil(PIECE);
            let mut head = vec![0; (HEAD + pieces + end.div_ceil(PIECE) + 1) * 8];
            file.read_exact_at(&mut head, 0).ok()?;
            let (checked, value) = head.split_at(head.len() - 8);
            if size != head.len() + words * 4 + end || value != check_value(0, checked).to_le_bytes() {
                return None;
            }
            let checks = &numbers(checked)[HEAD..];
            let mut block = Block { at: reserve(at, end)?, constants, variables, end, is_in_place: true, tables: Tables { words: vec![0; words], ends } };
            if block.at != at {
                return None;
            }
            let list = &mut block.tables.words;
            // SAFETY: each four bytes are a number, and `list` has so many.
            let tables = unsafe { std::slice::from_raw_parts_mut(list.as_mut_ptr().cast(), words * 4) };
            // SAFETY: new memory of this size, which only `block` knows.
            let memory = unsafe { std::slice::from_raw_parts_mut(at as *mut u8, end) };
            let is_right = read_pieces(file, head.len(), tables, &checks[..pieces], jobs) && read_pieces(file, head.len() + words * 4, memory, &checks[pieces..], jobs);
            is_right.then_some(block)
        }

        /// The keys of its parts.
        pub fn keys(&self) -> impl Iterator<Item = u128> + '_ {
            self.tables.keys()
        }
    }

    // ------------------------------------------------------------ blocks into a program

    /// Makes one program of the parts in these blocks whose key is used, and gives the address of
    /// its `main`. `None` if a name is missing or there twice.
    pub fn connect(blocks: Vec<Block>, is_used: impl Fn(u128) -> bool) -> Option<usize> {
        let parts: Vec<Vec<bool>> = blocks.iter().map(|b| b.keys().map(&is_used).collect()).collect();
        // The address of a name in one of the blocks.
        let find = |i: usize, name: &[u8], hash: u64| {
            let (symbols, tables) = (blocks[i].tables.symbols(), &blocks[i].tables);
            let from = symbols.partition_point(|s| whole(*s) < hash);
            let found = symbols[from..].iter().take_while(|s| whole(**s) == hash).find(|s| parts[i][s[3] as usize] && tables.name(s[4]) == name)?;
            Some(blocks[i].at + found[2] as usize)
        };
        // No block has a name twice. Here only the later ones look, because the first is the large one.
        for (i, block) in blocks.iter().enumerate().skip(1) {
            for s in block.tables.symbols().iter().filter(|s| parts[i][s[3] as usize]) {
                if (0..i).any(|before| find(before, block.tables.name(s[4]), whole(*s)).is_some()) {
                    return None;
                }
            }
        }
        for (i, block) in blocks.iter().enumerate() {
            let symbols = block.tables.symbols();
            let addresses: Vec<usize> = block.tables.wanted().iter().map(|[name, symbol]| {
                if let Some(s) = symbols.get(*symbol as usize).filter(|s| parts[i][s[3] as usize]) {
                    return block.at + s[2] as usize;
                }
                let name = block.tables.name(*name);
                let hash = hash(name);
                (0..blocks.len()).filter(|other| *other != i).find_map(|other| find(other, name, hash)).or_else(|| outside(name)).unwrap_or(0)
            }).collect();
            // A part that is not used can want something that is gone.
            if addresses.contains(&0) && block.tables.uses().iter().any(|[part, wanted]| parts[i][*part as usize] && addresses[*wanted as usize] == 0) {
                return None;
            }
            for [place, wanted] in block.tables.fills() {
                // SAFETY: `link` put each of these places into this block.
                unsafe { ((block.at + *place as usize) as *mut u64).write_unaligned(addresses[*wanted as usize] as u64) };
            }
            // The way through the stub is right, but it makes programs 10 to 40 percent slower.
            for [place, wanted] in block.tables.calls() {
                let (here, target) = (block.at + *place as usize, addresses[*wanted as usize]);
                // SAFETY: as above, and it is the place of an instruction.
                unsafe {
                    if let Some(code) = branch((here as *mut u32).read(), here, target) {
                        (here as *mut u32).write(code);
                    }
                }
            }
        }
        let main = b"_main";
        let main = (0..blocks.len()).find_map(|i| find(i, main, hash(main)))?;
        for block in &blocks {
            let at = |place: usize| (block.at + place) as *mut c_void;
            // SAFETY: the first two regions of the block, which nothing writes any more.
            unsafe {
                if mprotect(at(0), block.constants, READ | RUN) != 0 || mprotect(at(block.constants), block.variables - block.constants, READ) != 0 {
                    return None;
                }
                sys_icache_invalidate(at(0), block.constants);
            }
        }
        BLOCKS.store(Box::leak(Box::new(blocks)), Ordering::Release);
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

    // ------------------------------------------------------------ names of functions

    /// Null until a program is loaded. Only the tests load a second one.
    static BLOCKS: AtomicPtr<Vec<Block>> = AtomicPtr::new(std::ptr::null_mut());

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
        // SAFETY: null or a value that is never freed.
        let blocks = unsafe { BLOCKS.load(Ordering::Acquire).as_ref() };
        let code = |b: &Block| -> Range<usize> { b.at..b.at + b.constants };
        let Some(block) = blocks.and_then(|all| all.iter().find(|b| code(b).contains(&address))) else { return 0 };
        let functions = block.tables.functions();
        let Some(i) = functions.partition_point(|[start, _]| block.at + *start as usize <= address).checked_sub(1) else { return 0 };
        let [start, name] = functions[i];
        // Without the underscore that C puts in front.
        let name = block.tables.name(name)[1..].as_ptr().cast();
        // SAFETY: the runtime gives the address of an `Info`.
        unsafe { info.write(Info { file: c"".as_ptr(), base: std::ptr::null(), name, start: (block.at + start as usize) as *const c_void }) };
        1
    }
}
