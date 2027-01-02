// The part of the C output that writes maps: the functions of each map type, and the code for a
// literal, `m[key]`, `get`, `has`, `insert`, `remove` and a loop over the keys.
//
// Called by: `emit_c.rs` and `emit_own.rs`. The functions are methods of their `Emitter`.
// Depends on: `typed.rs`, and the part "map" of `runtime/vet_rt.h`, which explains the memory of a
// map: entries in their order, the slots that find them, and a bit for each hole.
//
// How a map looks in C: a map of type N is an `MN`, and its entries are `EN` with a key `k` and a
// value `v`. It is passed as a pointer, as a large struct is, and a look at it is its place.
//
// The functions of the map type 7:
//   hash7(key)               32 bits; the code for each part of the key stands inside
//   find7(m, key, hash)      the number of the entry, or -1
//   pack7(m)                 moves all entries together, so that no hole is left
//   grow7(m, memory)         the map with room for one more entry
//   insert7(m, k, v, memory) and remove7(m, key, out)
//   `eq7`, `show7`, `free7` and `copy7`, as for each other type
//
// Constraints:
// - The interpreter has another map (`map.rs`). Only the order of the keys, `len`, `==` and the
//   values can be seen, so only these must be the same.
// - Everything that goes over the entries leaves out the holes (`open_entries`).
// - `insert` and `remove` move entries, so no place of an entry may live across them. `own.rs`
//   refuses each program that needs one (C018), and a key in `m[key]` is ready before the place is.
// - A hole has the bytes of its old key and value, which belong to somebody else now.
// - `pack7` runs when most entries are holes, so one removal costs a constant time on average, a
//   loop is never much longer than the map, and the memory does not grow when keys come and go.

use crate::emit_c::{sized, value_line, Emitter, NUMBER};
use crate::interp::is_written_out;
use crate::lexer::Span;
use crate::typed::*;
use crate::value::{SHOWN, SHOWN_NUMBERS};
use std::fmt::Write;

/// The holes that a map may have besides one for each entry, as `FEW_HOLES` in `map.rs`.
const FEW_HOLES: usize = 8;

impl Emitter<'_> {
    // ------------------------------------------------------------ the functions of a type

    /// The parts of the definition of a map type, without its first and last line.
    pub(crate) fn map_body(&self, ty: TyId, out: &mut String) -> String {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        let _ = writeln!(out, "typedef struct {{\n  {} k;\n  {} v;\n}} E{ty};", self.stored_name(key), self.stored_name(value));
        format!("  int64_t cap;\n  E{ty} *a;\n  int64_t first;\n  int64_t used;\n  int64_t len;\n  uint64_t mask;\n")
    }

    fn empty_map(&self, ty: TyId) -> String {
        format!("(M{ty}){{.cap = 0, .a = (void *)(vet_no_keys + 1), .first = 0, .used = 0, .len = 0, .mask = 0}}")
    }

    /// The start of a loop over the entries of the map `m`, with the number `i`.
    fn open_entries(&mut self, m: &str) {
        self.open(&format!("for (int64_t i = {m}.first; i < {m}.used; i++) {{"));
        self.line(&format!("if (vet_is_hole({m}.a, {m}.mask, i)) continue;"));
    }

    /// The hash of a looked-at key in the C place `key`, as statements that change `h`.
    fn hash_parts(&mut self, ty: TyId, key: &str) {
        let p = self.p;
        match p.types[ty as usize] {
            Ty::Int | Ty::Limited(_) => self.line(&format!("h = vet_hash_int(h, (uint64_t){key});")),
            Ty::Bool => self.line(&format!("h = vet_hash_int(h, {key} ? 1 : 0);")),
            Ty::Text => self.line(&format!("h = vet_hash_text(h, {key});")),
            Ty::Enum(_) => self.line(&format!("h = vet_hash_int(h, {key}.tag);")),
            Ty::Struct(s) => {
                for f in &p.structs[s as usize].fields {
                    let part = self.look_at(f.ty, &format!("{key}.v_{}", f.name));
                    self.hash_parts(f.ty, &part);
                }
            }
            _ => unreachable!("the checker allows no such key"),
        }
    }

    /// The functions that only maps have. They stand before the others, which use them.
    pub(crate) fn map_functions(&mut self, ty: TyId) {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        let (owns_key, owns_value) = (self.p.is_owned(key), self.p.is_owned(value));
        let (look, k) = (self.look_param(key, "key"), self.param_place(key, "key"));
        let (key_name, value_name) = (self.type_name(key), self.type_name(value));
        let passed = self.arg(key, &k);
        // `hash7` of the key of an entry.
        let hash_of = |e: &Self, entry: &str| {
            let looked = e.look_at(key, &format!("{entry}.k"));
            format!("hash{ty}({})", e.arg(key, &looked))
        };

        // `if has(m, k) { m[k] = m[k] + 1; }` has three searches for one entry. `pure` tells Clang that a
        // search changes nothing, so it does the first one only. It cannot see this for the loop.
        self.open(&format!("static __attribute__((pure)) uint32_t hash{ty}({look}) {{"));
        self.line("uint64_t h = vet_hash_start();");
        self.hash_parts(key, &k);
        self.line("return (uint32_t)h;");
        self.close("}");

        self.open(&format!("static __attribute__((pure)) int64_t find{ty}(const M{ty} *m, {look}, uint32_t hash) {{"));
        self.line("const uint64_t *slots = vet_slots(m->a, m->mask);");
        self.open("for (uint64_t at = hash & m->mask; slots[at] != 0; at = (at + 1) & m->mask) {");
        self.line("if (slots[at] >> 32 != hash) continue;");
        self.line("int64_t entry = (int64_t)(slots[at] & 0xFFFFFFFF) - 1;");
        let other = self.look_at(key, "m->a[entry].k");
        let same = self.same(key, &other, &k);
        self.line(&format!("if ({same}) return entry;"));
        self.close("}");
        self.line("return -1;");
        self.close("}");

        self.open(&format!("static VET_APART void pack{ty}(M{ty} *m) {{"));
        self.line("int64_t count = 0;");
        self.open_entries("(*m)");
        self.open("if (count != i) {");
        let hash = hash_of(self, "m->a[i]");
        self.line(&format!("vet_move_key(m->a, m->mask, {hash}, i, count);"));
        self.line("m->a[count] = m->a[i];");
        self.close("}");
        self.line("count += 1;");
        self.close("}");
        self.line("vet_clear_holes(m->a, m->mask, m->used);");
        self.line("m->first = 0;");
        self.line("m->used = count;");
        self.close("}");

        // By value, as `vet_grow_text`.
        self.open(&format!("static VET_APART M{ty} grow{ty}(M{ty} m, const vet_site *memory) {{"));
        // Then at least half of the entries are holes.
        self.open("if (m.len < m.cap / 2) {");
        self.line(&format!("pack{ty}(&m);"));
        self.line("return m;");
        self.close("}");
        self.line("uint64_t mask = m.cap == 0 ? 7 : m.mask * 2 + 1;");
        self.line(&format!("M{ty} out = {{.cap = vet_map_cap(mask), .a = vet_alloc_map(mask, sizeof(E{ty}), memory), .first = 0, .used = 0, .len = m.len, .mask = mask}};"));
        self.open_entries("m");
        self.line("out.a[out.used] = m.a[i];");
        let hash = hash_of(self, "m.a[i]");
        self.line(&format!("vet_put_key(out.a, mask, {hash}, out.used);"));
        self.line("out.used += 1;");
        self.close("}");
        self.line("if (m.cap != 0) vet_free(vet_map_block(m.a, m.mask));");
        self.line("return out;");
        self.close("}");

        self.open(&format!("static void insert{ty}(M{ty} *restrict m, {key_name} k, {value_name} v, const vet_site *memory) {{"));
        let looked = self.look_at(key, "k");
        let looked = self.arg(key, &looked);
        self.line(&format!("uint32_t hash = hash{ty}({looked});"));
        self.line(&format!("int64_t entry = find{ty}(m, {looked}, hash);"));
        self.open("if (entry >= 0) {");
        // The entry keeps its key.
        if owns_key {
            self.free_value(key, "k");
        }
        if owns_value {
            self.free_value(value, "m->a[entry].v");
        }
        self.line("m->a[entry].v = v;");
        self.line("return;");
        self.close("}");
        self.line(&format!("if (VET_RARE(m->used == m->cap)) *m = grow{ty}(*m, memory);"));
        self.line("vet_put_key(m->a, m->mask, hash, m->used);");
        self.line("m->a[m->used].k = k;");
        self.line("m->a[m->used].v = v;");
        self.line("m->used += 1;");
        self.line("m->len += 1;");
        self.close("}");

        // `out` is the field of an `Option`.
        let stored = self.stored_name(value);
        self.open(&format!("static bool remove{ty}(M{ty} *restrict m, {look}, {stored} *restrict out) {{"));
        self.line(&format!("uint32_t hash = hash{ty}({passed});"));
        self.line(&format!("int64_t entry = find{ty}(m, {passed}, hash);"));
        self.line("if (entry < 0) return false;");
        self.line("*out = m->a[entry].v;");
        if owns_key {
            self.free_value(key, "m->a[entry].k");
        }
        self.line("vet_drop_key(m->a, m->mask, hash, entry);");
        self.line("m->len -= 1;");
        // Each hole is passed here once. Without this, a loop that only takes the first key passes
        // all of them each time.
        self.line("while (m->first < m->used && vet_is_hole(m->a, m->mask, m->first)) m->first += 1;");
        self.line(&format!("if (VET_RARE(m->used > 2 * m->len + {FEW_HOLES})) pack{ty}(m);"));
        self.line("return true;");
        self.close("}");
    }

    /// The middle of `eqN` for the maps `x` and `y`.
    pub(crate) fn map_equality(&mut self, ty: TyId, x: &str, y: &str) {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        self.line(&format!("if ({x}.len != {y}.len) return false;"));
        self.open_entries(x);
        let looked = self.look_at(key, &format!("{x}.a[i].k"));
        let looked = self.arg(key, &looked);
        self.line(&format!("int64_t other = find{ty}(&{y}, {looked}, hash{ty}({looked}));"));
        self.line("if (other < 0) return false;");
        let (a, b) = (self.look_at(value, &format!("{x}.a[i].v")), self.look_at(value, &format!("{y}.a[other].v")));
        let same = self.same(value, &a, &b);
        self.line(&format!("if (!({same})) return false;"));
        self.close("}");
    }

    /// The middle of `showN`, as `write_value` in `value.rs`.
    pub(crate) fn map_show(&mut self, ty: TyId, x: &str) {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        self.line("vet_err(\"map [\", 5);");
        self.line("int64_t shown = 0;");
        self.open_entries(x);
        self.line("if (shown > 0) vet_err(\", \", 2);");
        self.open(&format!("if (shown == {SHOWN} || *left == 0) {{"));
        self.line("vet_err(\"... \", 4);");
        self.line(&format!("vet_err_int({x}.len - shown);"));
        self.line("vet_err(\" more\", 5);");
        self.line("break;");
        self.close("}");
        for (ty, part) in [(key, "k"), (value, "v")] {
            let looked = self.look_at(ty, &format!("{x}.a[i].{part}"));
            let show = self.show(ty, &looked, "left");
            self.line(&show);
            if part == "k" {
                self.line("vet_err(\": \", 2);");
            }
        }
        self.line("shown += 1;");
        self.close("}");
        self.line("vet_err(\"]\", 1);");
    }

    /// The middle of `freeN`.
    pub(crate) fn map_free(&mut self, ty: TyId, x: &str) {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        let parts: Vec<(TyId, &str)> = [(key, "k"), (value, "v")].into_iter().filter(|(ty, _)| self.p.is_owned(*ty)).collect();
        if !parts.is_empty() {
            self.open_entries(x);
            for (ty, part) in parts {
                self.free_value(ty, &format!("{x}.a[i].{part}"));
            }
            self.close("}");
        }
        self.line(&format!("if ({x}.cap != 0) vet_free(vet_map_block({x}.a, {x}.mask));"));
    }

    /// The middle of `copyN`. The copy has no holes and only the memory that it needs, so its time
    /// depends on `len` alone. `x` can have much more.
    pub(crate) fn map_copy(&mut self, ty: TyId, x: &str) {
        let (key, value) = self.p.map_parts(ty).expect("a map");
        self.line(&format!("if ({x}.len == 0) return {};", self.empty_map(ty)));
        self.line(&format!("uint64_t mask = vet_map_mask({x}.len);"));
        self.line(&format!("M{ty} out = {{.cap = vet_map_cap(mask), .a = vet_alloc_map(mask, sizeof(E{ty}), site), .first = 0, .used = 0, .len = {x}.len, .mask = mask}};"));
        self.open_entries(x);
        for (ty, part) in [(key, "k"), (value, "v")] {
            let place = format!("{x}.a[i].{part}");
            let copy = if self.p.is_owned(ty) { self.copy_with(ty, &self.look_at(ty, &place), "site") } else { place };
            self.line(&format!("out.a[out.used].{part} = {copy};"));
        }
        let looked = self.look_at(key, &format!("{x}.a[i].k"));
        let looked = self.arg(key, &looked);
        self.line(&format!("vet_put_key(out.a, mask, hash{ty}({looked}), out.used);"));
        self.line("out.used += 1;");
        self.close("}");
        self.line("return out;");
    }

    // ------------------------------------------------------------ expressions

    /// A key where the program only looks at it: as an argument of `find7`, and as a place.
    fn looked_key(&mut self, id: ExprId) -> String {
        let ty = self.p.exprs[id as usize].ty;
        if self.p.is_owned(ty) { self.look(id) } else { self.value(id) }
    }

    /// A temporary with the number of the entry of `key` in the map at `place`, or -1.
    fn found(&mut self, ty: TyId, place: &str, key: &str) -> String {
        let (key_ty, _) = self.p.map_parts(ty).expect("a map");
        let key = self.arg(key_ty, key);
        self.temp(INT, &format!("find{ty}(&{place}, {key}, hash{ty}({key}))"))
    }

    /// The place of the value of `key` in the map of type `ty` at `place`, which has the source
    /// text `name`. R018 when the map does not have the key.
    pub(crate) fn map_value(&mut self, key: ExprId, ty: TyId, place: &str, name: &str, at: Span) -> String {
        let looked = self.looked_key(key);
        let entry = self.found(ty, place, &looked);
        let stop = self.missing_key(key, name, at);
        let passed = self.arg(self.p.exprs[key as usize].ty, &looked);
        self.line(&format!("if (VET_RARE({entry} < 0)) {stop}({passed}, {place}.len);"));
        format!("{place}.a[{entry}].v")
    }

    /// The function that stops the program with R018. It gets the key and the length of the map.
    fn missing_key(&mut self, key: ExprId, name: &str, at: Span) -> String {
        let ty = self.p.exprs[key as usize].ty;
        let head = self.head("R018", format!("the key {NUMBER} is not in the map"), at);
        let (head, rest) = head.split_once(NUMBER).expect("the message has the key");
        let value = self.param_place(ty, "key");
        let show = self.show(ty, &value, "&left");
        let line = if is_written_out(self.p, key) { String::new() } else { self.operand_line(key) };
        let length = value_line(&format!("len({name})"));
        let mut body = String::new();
        let mut shown = |before: &str, after: &str| {
            let _ = writeln!(body, "  {{\n    int left = {SHOWN_NUMBERS};\n    vet_err({});\n    {show}\n    vet_err_str((vet_str){{{}}});\n  }}", sized(before), sized(after));
        };
        // The place in `rest` can have marks for its line, which only `vet_err_str` knows.
        shown("", rest);
        if !line.is_empty() {
            shown(&line, "\n");
        }
        // In `m[len(m)]` the key has the same name.
        if line != length {
            let _ = writeln!(body, "  vet_err({});\n  vet_err_int(len);\n  vet_err(\"\\n\", 1);", sized(&length));
        }
        let stop = format!("c{}", self.number());
        let (param, end) = (self.look_param(ty, "key"), self.blame());
        let _ = writeln!(self.data, "VET_STOP void {stop}({param}, int64_t len) {{\n  vet_bug_begin((vet_str){{{}}});\n{body}  vet_bug_end((vet_str){{{}}});\n}}", sized(head), sized(&end));
        stop
    }

    /// `get` and `has`.
    pub(crate) fn look_in_map(&mut self, id: ExprId, func: Builtin, args: &[ExprId]) -> String {
        let (e, ty) = (&self.p.exprs[id as usize], self.p.exprs[args[0] as usize].ty);
        let map = self.look(args[0]);
        let key = self.looked_key(args[1]);
        let entry = self.found(ty, &map, &key);
        if func == Builtin::Has {
            return self.temp(BOOL, &format!("{entry} >= 0"));
        }
        // An owned value in it is only looked at, so nobody frees this temporary.
        let option = self.temp(e.ty, "{0}");
        self.open(&format!("if ({entry} >= 0) {{"));
        self.line(&format!("{option}.tag = 1;"));
        self.line(&format!("{option}.u.v_Some.v_value = {map}.a[{entry}].v;"));
        self.close("}");
        option
    }

    /// `insert` and `remove` of the map of type `ty` at `place`. As in `change_list`, the arguments are
    /// ready before the map is read.
    pub(crate) fn change_map(&mut self, id: ExprId, func: Builtin, place: &str, ty: TyId, args: &[ExprId]) -> String {
        let e = &self.p.exprs[id as usize];
        if func == Builtin::MapInsert {
            let key = self.value_before(args[0], &args[1..]);
            let value = self.value(args[1]);
            self.insert(ty, place, [&key, &value], e.span);
            return String::new();
        }
        let key = self.looked_key(args[0]);
        let key = self.arg(self.p.exprs[args[0] as usize].ty, &key);
        let option = self.temp(e.ty, "{0}");
        self.line(&format!("if (remove{ty}(&{place}, {key}, &{option}.u.v_Some.v_value)) {option}.tag = 1;"));
        if self.p.is_owned(e.ty) {
            self.alive.push((e.ty, option.clone()));
        }
        option
    }

    /// Gives a key and its value to a map.
    fn insert(&mut self, ty: TyId, place: &str, [key, value]: [&str; 2], at: Span) {
        self.given(key);
        self.given(value);
        let memory = self.memory_site(at);
        self.line(&format!("insert{ty}(&{place}, {key}, {value}, {memory});"));
    }

    /// A map literal. It is a temporary from the start, so a `?` in an entry frees the ones before it.
    pub(crate) fn map(&mut self, ty: TyId, entries: &[ExprId], at: Span) -> String {
        let empty = self.empty_map(ty);
        if entries.is_empty() {
            return self.temp(ty, &empty);
        }
        let map = self.owned_temp(ty, &empty);
        for entry in entries.chunks_exact(2) {
            let key = self.value_before(entry[0], &entry[1..]);
            let value = self.value(entry[1]);
            self.insert(ty, &map, [&key, &value], at);
        }
        map
    }

    /// The start of a loop over the keys of the map at `place`: `name` is the variable of the loop. The
    /// body can change values in their places, but not the keys (C018), so a copy of the
    /// struct stays right.
    pub(crate) fn open_keys(&mut self, ty: TyId, place: &str, name: &str) {
        let (key, _) = self.p.map_parts(ty).expect("a map");
        let map = self.temp(ty, place);
        let at = format!("i{}", self.number());
        self.open(&format!("for (int64_t {at} = {map}.first; {at} < {map}.used; {at}++) {{"));
        self.line(&format!("if (vet_is_hole({map}.a, {map}.mask, {at})) continue;"));
        self.line(&format!("{} {name} = {map}.a[{at}].k;", self.type_name(key)));
    }
}
