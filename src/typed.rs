// Typed tree: a Vet program after all names and types are resolved. The
// interpreter and the C emitter run this tree and nothing else, so it holds
// indexes for execution, and names and spans for reports.
//
// Built by: `types.rs`. Checked by: `rules.rs` and `own.rs`. Read by: the interpreter
// (Task 5), the input generator (Task 6) and the C emitter (Task 8).
// Depends on: `lexer.rs` for `Span`, `ast.rs` for the operators and for `Output`.
//
// Constraints:
// - Everything lives in the `Vec`s of `Program` and is named by index. Equal
//   types have equal `TyId`s, so types are compared by number. A type with type
//   parameters, such as `Option<T>`, has no entry of its own: each use with other types
//   is a normal struct or enum here (`args`), a copy of the declaration.
// - Only declarations with type parameters have `Ty::Param`, or a type that holds one. No
//   local, field or value of the program does. Such a type stays in `types` with the size
//   0, and the C emitter skips it.
// - A function with type parameters is here once for each list of types that a call gives
//   it, as a normal function (`type_args`). All of them have the same name and the same
//   spans. The first `declared` functions are those of the source, where such a function
//   stands with `Int` for each parameter, and all tools that ask for "the function here"
//   mean this one.
// - `check_types` works on a tree with `Ty::Param` in it first, where a parameter of a
//   function is an owned type that nobody knows. `rules.rs` and `own.rs` see that tree too,
//   but it never leaves `check_types`.
// - A `Program` that `check_types` returns as `Ok` never contains a `Hole` node
//   or the type `UNKNOWN`. They exist only while a program with errors is
//   checked; then `check_types` returns the reports and not the program.
// - Every array has at least one element, every struct a field and every enum a
//   variant (the parser refuses the others). A list can be empty. A type has at most 200
//   levels, also through lists, so recursion over types is safe.
// - Evaluation is left to right. Fields of a struct literal are kept in source
//   order for this reason, each with its field number. An assignment evaluates
//   and range-checks each index of its place from left to right, then
//   evaluates the value, then stores. An `Edit` finds its place when its turn comes,
//   and the called function gets it when all arguments are there. `insert` and `remove`
//   check their index only then, because an argument can change the list. A `Part` evaluates its
//   text, `from` and `to`, and then checks the range and both cuts. The key of a map takes part
//   in all of this as an index does: a missing one is found where an index would be checked.
// - A map keeps its keys in the order in which they were added, and nothing shows more than that
//   order. Its keys are of the types in `is_key`, so a key has no `Float`, no list and no map.
// - All `Func::olds` are calculated once, after the last `requires` and before the body, also
//   if `ensures` skips the place of one. They live until the last `ensures`, or until an error
//   leaves the function.
// - Each owned value (`Program::owned`) has one owner at each point. `own.rs` checks
//   that and then writes into the tree where values are freed: `TStmtKind::Free`,
//   `frees` and `exit_frees`. Both engines only follow these lists. A program
//   without owned values has none of them.
// - An integer literal with a minus sign is one `Int` node. So the lowest Int
//   needs no negation, which would overflow.
// - A name in the tree has no file: two types `Token` of two files are two entries with the
//   same name. Only a text for a reader has `lexer.Token` (`name_for`), and it depends on the
//   file of the reader. So nothing that is compared or hashed depends on who uses a file.

use crate::ast::{BinOp, Output, UnOp};
use crate::files::File;
use crate::infer::MAX_NAME;
use crate::lexer::Span;
use crate::limits::LimitDef;
use crate::uses::{add_line, AT_THE_TOP};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::ops::Range;

pub type TyId = u32;
pub type ExprId = u32;
pub type StmtId = u32;
/// Index into `Func::locals`.
pub type LocalId = u32;

// The first five types of every program.
pub const INT: TyId = 0;
pub const FLOAT: TyId = 1;
pub const BOOL: TyId = 2;
pub const TEXT: TyId = 3;
pub const UNIT: TyId = 4;
/// Marks a type (or an entry of `Func::errors`) that an error left unresolved.
/// Never present in a program that `check_types` returns.
pub const UNKNOWN: TyId = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Int,
    Float,
    Bool,
    /// Owned, as a list is, and so is each type that holds one of them.
    Text,
    /// The result of a function without `->`. No local, field or argument has it.
    Unit,
    /// `len` is at least 1.
    Array { elem: TyId, len: u32 },
    /// Always owned, also with plain elements.
    List { elem: TyId },
    /// Always owned, also with plain keys and values.
    Map { key: TyId, value: TyId },
    /// Index into `Program::structs`.
    Struct(u32),
    /// Index into `Program::enums`.
    Enum(u32),
    /// Index into `Program::enums`, for a definition with `is_error`.
    Error(u32),
    /// Index into `Program::params`.
    Param(u32),
    /// An `Int` with a limit: an index into `Program::limits`. Only a literal inside the limit, a
    /// `TExprKind::Limit` and what stores the value of one have this type. An expression whose
    /// value is only read as a number has the type `INT`, also if it is a variable with this type.
    Limited(u32),
}

/// A name such as `T` in a declaration. Two declarations with the same name in the same
/// place share it, because their types never meet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeParam {
    pub name: String,
    /// 1 for the `B` of `Pair<A, B>`.
    pub place: u32,
    /// Whether a function declares it. Then its body must work also for an owned type. A
    /// struct or an enum is owned or not by the types of each copy.
    pub of_function: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub types: Vec<Ty>,
    pub params: Vec<TypeParam>,
    /// The bytes of a value of each type in a native program, by `TyId`. 0 for `UNIT` and
    /// for a type that holds a `Ty::Param`: no value has them.
    pub sizes: Vec<u64>,
    /// What the address of such a value is a multiple of, also by `TyId`. It gives the order of the
    /// fields in memory.
    pub aligns: Vec<u64>,
    /// Whether a value of the type has memory of its own, by `TyId`. See `is_owned`.
    pub owned: Vec<bool>,
    pub structs: Vec<StructDef>,
    /// Enums and errors.
    pub enums: Vec<EnumDef>,
    /// The limited types in source order.
    pub limits: Vec<LimitDef>,
    /// First the declared ones in source order, then the other copies.
    pub funcs: Vec<Func>,
    /// How many of `funcs` are declared ones.
    pub declared: u32,
    pub exprs: Vec<TExpr>,
    pub stmts: Vec<TStmt>,
    pub consts: Vec<Const>,
    /// The place of each name in `consts` for each file, because `const_at` runs for each
    /// literal.
    pub const_names: Vec<HashMap<String, usize>>,
    /// The source text that every span points into. A bug report names its
    /// values with it.
    pub text: String,
    /// The name and the whole source of each declaration, in source order. `remember.rs` finds
    /// there what a function depends on.
    pub items: Vec<(String, Span)>,
    /// The start file is the last one. Items are in the order of their files.
    pub files: Vec<File>,
    /// The file whose reader gets the names that `type_name` writes. Only `check_types` sets
    /// it, for the file that it checks. The later stages say whom a name is for.
    pub viewer: u32,
}

/// A `const`. A use of it is a literal in the tree, and the span of that is the name.
#[derive(Clone, Debug)]
pub struct Const {
    /// Without a file.
    pub name: String,
    /// Span of the name in the declaration.
    pub span: Span,
    pub is_pub: bool,
    /// An `Int`, `Float`, `Bool` or `Text`.
    pub value: TExprKind,
    /// Written as `'a'`, or as the name of such a constant.
    pub is_char: bool,
}

/// Where a struct or an enum comes from when it is a copy of a declaration with type
/// parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CopyOf {
    /// The number of the declaration. See `infer.rs`.
    pub generic: u32,
    /// One type for each parameter. Never holds `UNKNOWN`.
    pub args: Vec<TyId>,
}

/// A declared struct, or one copy of it for the types in `copy_of`. Copies come after all
/// declared ones.
#[derive(Clone, Debug)]
pub struct StructDef {
    /// With the types: `Pair<Int, Text>`.
    pub name: String,
    /// Span of the name.
    pub span: Span,
    pub ty: TyId,
    pub copy_of: Option<CopyOf>,
    pub fields: Vec<FieldDef>,
}

/// A declared enum or error, or a copy as for `StructDef`.
#[derive(Clone, Debug)]
pub struct EnumDef {
    /// With the types: `Option<Int>`.
    pub name: String,
    /// Empty for a copy of `Option`, which is written nowhere. So are the spans in its
    /// variants.
    pub span: Span,
    pub ty: TyId,
    pub is_error: bool,
    pub copy_of: Option<CopyOf>,
    pub variants: Vec<VariantDef>,
}

/// How the number of a variant is stored: the bytes and the C type. The size of an enum and its C
/// text must agree, so both ask here.
pub fn tag(variants: usize) -> (u64, &'static str) {
    if variants <= 256 { (1, "uint8_t") } else { (4, "uint32_t") }
}

impl StructDef {
    /// The name without types, as a report writes a value.
    pub fn plain_name(&self) -> &str {
        without_types(&self.name)
    }
}

impl EnumDef {
    /// The name without types, as in `Option.None`: values and patterns have none.
    pub fn plain_name(&self) -> &str {
        without_types(&self.name)
    }
}

fn without_types(name: &str) -> &str {
    name.split('<').next().unwrap_or(name)
}

/// `Pair` and `Int, Text` give `Pair<Int, Text>`. Long types end with `..`.
pub(crate) fn with_types(name: &str, types: &str) -> String {
    match types.char_indices().nth(MAX_NAME) {
        Some((end, _)) => format!("{name}<{}..>", &types[..end]),
        None => format!("{name}<{types}>"),
    }
}

#[derive(Clone, Debug)]
pub struct VariantDef {
    pub name: String,
    pub span: Span,
    /// Empty for a plain variant.
    pub fields: Vec<FieldDef>,
}

#[derive(Clone, Debug)]
pub struct FieldDef {
    pub name: String,
    /// Span of `name: Type`.
    pub span: Span,
    pub ty: TyId,
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: String,
    /// Span of the name where it is declared.
    pub span: Span,
    pub ty: TyId,
    /// True only for `var`.
    pub is_var: bool,
    pub hold: Hold,
}

/// What a function may do with the value of a local. Apart from `Edit`, it matters only for
/// owned types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hold {
    /// The function owns the value: a `let`, a `var` or a `take` parameter, or a name in
    /// a pattern when the `match` or `catch` owns the value. Also each parameter with a
    /// plain type, which is a copy.
    Own,
    /// The value belongs to something else: a `read` parameter, a name of a loop, or a
    /// name in a pattern when the `match` looks into a variable or a temporary.
    Look,
    /// An `edit` parameter. The place belongs to the caller. The function can change it,
    /// also when the type is plain, and an owned value must be there at each way out.
    Edit,
    /// An `edit` parameter with the type `[T]`: a run of elements of a list or an array that
    /// belongs to the caller. The function can change the elements and never how many there
    /// are. Its `Local::ty` is `List<T>`, so everything that looks at a list works on it.
    EditRun,
}

impl Local {
    /// Whether an assignment and `edit` work on it, or for a run on its elements.
    pub fn can_change(&self) -> bool {
        self.is_var || self.is_edit()
    }

    /// Whether the value belongs to the caller, who sees each change.
    pub fn is_edit(&self) -> bool {
        matches!(self.hold, Hold::Edit | Hold::EditRun)
    }
}

/// A variable, or a part of it, that a function owns or has as `edit`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OwnPath {
    pub local: LocalId,
    /// The fields after the variable, from the outside. Empty for the whole variable.
    pub fields: Vec<u32>,
}

impl OwnPath {
    /// Whether the other path is this one or a part of it.
    pub fn holds(&self, other: &OwnPath) -> bool {
        self.local == other.local && other.fields.starts_with(&self.fields)
    }
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    /// Span of the name.
    pub span: Span,
    pub is_pub: bool,
    /// The names between `<` and `>`, and the type that this copy has for each. Both are
    /// empty for a function without type parameters.
    pub type_params: Vec<String>,
    pub type_args: Vec<TyId>,
    pub params: Vec<Local>,
    /// Every local of the function, one slot per declaration. The parameters
    /// come first, in order. Names bound by a `match` or `catch` inside a
    /// contract or an example, and the values of `olds`, also have a slot here.
    pub locals: Vec<Local>,
    /// `UNIT` when there is no `->`.
    pub ret: TyId,
    /// Declared error types, as indexes into `Program::enums`.
    pub errors: Vec<u32>,
    /// Where each entry of `errors` is written.
    pub error_spans: Vec<Span>,
    /// True when `effects Console` is declared.
    pub uses_console: bool,
    pub console_span: Option<Span>,
    /// It calls `wait_byte`, maybe through others. `vet check` gives it a list of keys.
    pub waits: bool,
    pub requires: Vec<Contract>,
    pub ensures: Vec<Contract>,
    /// The values for `ensures` from before the body, in the order of the text.
    pub olds: Vec<Old>,
    /// Empty in a copy that is not a declared function: an example has its own types.
    pub examples: Vec<Example>,
    pub body: Vec<StmtId>,
    /// Its own expressions and statements, also those of its contracts and examples. A copy
    /// has its own. Only two things that `own.rs` adds later are in no range: the `Local`
    /// inside a new `Take`, and each `Free`.
    pub exprs: Range<ExprId>,
    pub stmts: Range<StmtId>,
    /// The body and the examples are not here, because nobody needed them so far. The rest is
    /// right. A run that comes here ends, and `skip.rs` starts it again with the body.
    pub is_stub: bool,
}

/// `span` is the whole clause. The condition alone is the span of `expr`.
#[derive(Clone, Debug)]
pub struct Contract {
    pub expr: ExprId,
    pub debug: bool,
    pub span: Span,
}

/// One `old(..)` of a function.
#[derive(Clone, Debug)]
pub struct Old {
    /// What stands between the parentheses.
    pub expr: ExprId,
    /// Keeps the value. Its name is the source text `old(..)`, for the lines of a report, so
    /// no name of the program is equal to it.
    pub local: LocalId,
    /// The number of the `ensures` that it stands in. Native code has no value for a clause
    /// that it does not check.
    pub ensures: u32,
}

/// Without `fails`, `expr` is a `Bool` and must be true, or it is `UNIT` and must end
/// normally. With it, `expr` can have any type and must fail with that error type and
/// variant number. Calls in `expr` can fail without `Try` or `Catch`. An
/// example cannot read the parameters. With `output`, `expr` is one call of `main`, alone or on
/// the left side of `==`. Alone, its exit code must be 0, and then `expr` can be an `Int`.
#[derive(Clone, Debug)]
pub struct Example {
    pub expr: ExprId,
    pub fails: Option<(TyId, u32)>,
    pub output: Option<Output>,
    /// Without `output`, because the expected texts can be very long.
    pub span: Span,
}

// ---------------------------------------------------------------- statements

#[derive(Clone, Debug)]
pub struct TStmt {
    pub kind: TStmtKind,
    pub span: Span,
}

/// Each `frees` holds what `own.rs` found: the values that end at this place.
#[derive(Clone, Debug)]
pub enum TStmtKind {
    /// `let` and `var`.
    Let { local: LocalId, init: ExprId },
    /// `frees` is what is left of the old value of a variable or a field. It goes after the
    /// new value is made and before it is stored. For an element it is empty: nothing can
    /// be taken out of one, so its old value is always whole and ends at the same moment.
    Assign { place: Place, value: ExprId, frees: Vec<OwnPath> },
    /// A call, maybe with `Try` or `Catch`. The result is dropped.
    Expr(ExprId),
    /// `otherwise` is empty without `else`. `else if` is one nested `If`.
    If { cond: ExprId, then: Vec<StmtId>, otherwise: Vec<StmtId> },
    /// `exit_frees` belongs to the normal end of the loop. A `break` jumps behind it
    /// and has its own `Free` before it.
    While { cond: ExprId, body: Vec<StmtId>, exit_frees: Vec<OwnPath> },
    /// `start` and `end` are evaluated once. `end` is not included.
    For { local: LocalId, start: ExprId, end: ExprId, body: Vec<StmtId>, exit_frees: Vec<OwnPath> },
    /// `items` is a text, a list, an array or a map, which the loop looks at once, at its start. The
    /// local is the number of each character in turn, or each element, or each key. It owns nothing.
    /// The values of a map can change in the loop, and its keys cannot.
    ForEach { local: LocalId, items: ExprId, body: Vec<StmtId>, exit_frees: Vec<OwnPath> },
    Match { scrutinee: ExprId, arms: Vec<TStmtArm> },
    /// `frees` goes after the value is made, as in `Fail`.
    Return { value: Option<ExprId>, frees: Vec<OwnPath> },
    /// The expression has an error type that the function declares.
    Fail { value: ExprId, frees: Vec<OwnPath> },
    Break,
    Continue,
    /// Not written in the source: ends the life of these values.
    Free(Vec<OwnPath>),
}

/// The target of an assignment or an `Edit`: a `var` or an `edit` parameter, then fields
/// and elements of it. An `Edit` for a run can end with one `Part`. `own.rs` also describes
/// what an expression looks at with it, where more steps can be parts.
#[derive(Clone, Debug)]
pub struct Place {
    pub local: LocalId,
    pub steps: Vec<PlaceStep>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PlaceStep {
    pub kind: StepKind,
    /// Type of the place after this step.
    pub ty: TyId,
    /// The place up to and including this step, such as `a.b[i]`.
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StepKind {
    Field(u32),
    Index(ExprId),
    /// The value of this key in a map. The step only looks at the key.
    Key(ExprId),
    /// Only fields and indexes come before it, and other parts.
    Part(ExprId, ExprId),
}

impl StepKind {
    /// How many values the step needs when the program runs.
    pub fn values(&self) -> usize {
        match self {
            StepKind::Field(_) => 0,
            StepKind::Index(_) | StepKind::Key(_) => 1,
            StepKind::Part(..) => 2,
        }
    }
}

#[derive(Clone, Debug)]
pub struct TStmtArm {
    pub pat: TPattern,
    pub body: Vec<StmtId>,
    pub span: Span,
}

// ---------------------------------------------------------------- expressions

#[derive(Clone, Debug)]
pub struct TExpr {
    pub kind: TExprKind,
    pub ty: TyId,
    pub span: Span,
}

/// Where a `Builtin::Print` puts its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrintTo {
    /// `print`: the standard output, with a line end.
    Line,
    /// `write`: the standard output, without a line end.
    Part,
    /// `print_error`: the standard error, with a line end.
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    /// `print`, `write` and `print_error` of one `Int`, `Float`, `Bool` or `Text`. They need
    /// the Console effect. One variant, because only the end of the text and its place differ.
    Print(PrintTo),
    /// The elements of an array or a list, or the bytes of a text. The argument is still
    /// evaluated.
    Len,
    Sqrt,
    ToFloat,
    ToInt,
    /// A second value from an owned one.
    Copy,
    /// The text that `print` shows for an `Int`, a `Float` or a `Bool`.
    ToText,
    /// Puts the second text after the first one, which is an `Edit`. Gives no value.
    Append,
    /// Puts the character with this number after the text, which is an `Edit`. Gives no
    /// value. R010 if no character has the number. Or puts the value after the last
    /// element of a list.
    Push,
    /// Moves the last element out of a list, as an `Option`: `None` if the list is empty.
    Pop,
    /// Puts a value before the element with this index, or at the end. Gives no value.
    Insert,
    /// Moves the element with this index out of a list. The later ones move one place.
    Remove,
    /// One byte of a text, as an `Int` from 0 to 255. The second argument is its index.
    ByteAt,
    /// Exchanges the two elements with these indexes, which can be equal. The first argument
    /// is an `Edit` for a run. Gives no value.
    Swap,
    /// Waits for one byte of the standard input, at most as many milliseconds as the argument
    /// has, which is an `Edit`, and takes the time that passed from it. An `Option`: after
    /// `None`, the argument is 0 if the time is over, and more if the input has ended. R017 if
    /// it is below 0. Needs the Console effect.
    WaitByte,
    /// The value of a key in a map, as an `Option`. If the value is owned, the result looks into
    /// the map as a `Part` looks into a text, and never owns anything. Else it is a copy.
    Get,
    /// Whether a map has this key.
    Has,
    /// Puts a value into a map. A key that is there already keeps its place, and the old value and
    /// the new key end. Gives no value.
    MapInsert,
    /// Moves the value of a key out of a map, as an `Option`. The key ends. The others keep their
    /// order.
    MapRemove,
    /// `Month.from(n)`: the Int as a value of the limited type, as an `Option`: `None` if it is
    /// outside. Never a bug. The type of the expression says which limit, see `asked_limit`.
    From,
}

impl Builtin {
    /// What the function does with each argument, in order.
    pub fn holds(self) -> &'static [Hold] {
        match self {
            Builtin::Append | Builtin::MapRemove => &[Hold::Edit, Hold::Look],
            Builtin::Get | Builtin::Has => &[Hold::Look, Hold::Look],
            Builtin::Push | Builtin::Remove => &[Hold::Edit, Hold::Own],
            Builtin::Pop | Builtin::WaitByte => &[Hold::Edit],
            Builtin::Insert | Builtin::MapInsert => &[Hold::Edit, Hold::Own, Hold::Own],
            Builtin::ByteAt => &[Hold::Look, Hold::Own],
            Builtin::Swap => &[Hold::EditRun, Hold::Own, Hold::Own],
            _ => &[Hold::Look],
        }
    }
}

#[derive(Clone, Debug)]
pub enum TExprKind {
    /// Also a character literal: it is the number of the character.
    Int(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    Local(LocalId),
    /// The returned value, only inside `ensures`.
    Result,
    /// `old(..)`, only inside `ensures`: the value of this local, see `Func::olds`. The
    /// expression that gives it is not a child, because it runs somewhere else.
    Old(LocalId),
    Array(Vec<ExprId>),
    /// The elements of a new list, maybe none.
    List(Vec<ExprId>),
    /// A new map: each key and then its value, maybe none. Of two equal keys the last value wins,
    /// as with `MapInsert`.
    Map(Vec<ExprId>),
    /// `elem` is evaluated once. `len` is at least 1.
    Repeat { elem: ExprId, len: u32 },
    /// A new list with `count` times the plain value `elem`, which is evaluated once and
    /// first. R009 if `count` is below 0.
    ListRepeat { elem: ExprId, count: ExprId },
    /// All fields of the struct, in source order.
    Struct { id: u32, fields: Vec<FieldValue> },
    /// An enum or error value. `id` is an index into `Program::enums`.
    Variant { id: u32, variant: u32, fields: Vec<FieldValue> },
    Unary { op: UnOp, operand: ExprId },
    /// The Int `value` as a value of the limited type `of`. R019 if it is outside. The type of
    /// this expression is `Int` where the checked number is read as one: `Month(n) + 1`.
    /// `is_argument`: the value goes to a parameter, and nobody wrote the name of the type here.
    Limit { value: ExprId, of: TyId, is_argument: bool },
    /// Both sides have the same type. `&&` and `||` skip the right side when
    /// the left side decides. `frees` is for the way that skips: what the right side
    /// takes is gone after both ways.
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId, frees: Vec<OwnPath> },
    /// `base` is a struct.
    Field { base: ExprId, field: u32 },
    /// `base` is an array or a list.
    Index { base: ExprId, index: ExprId },
    /// `base[key]`: the value of a key that the map `base` has. R018 if it has not.
    Key { base: ExprId, key: ExprId },
    /// `base[from..to]`: the bytes of a text, or the elements of an array or a list, from
    /// `from` to before `to`. The part of an array has the type `List<T>`. The value looks
    /// into the base and never owns anything, so it stands only where a value is looked at.
    Part { base: ExprId, from: ExprId, to: ExprId },
    Call { func: u32, args: Vec<ExprId> },
    Builtin { func: Builtin, args: Vec<ExprId> },
    /// `take x` or `take x.a`: the value moves out of the variable, or out of one field of
    /// it. The operand is a `Local` with only `Field`s around it.
    Take(ExprId),
    /// `edit x.y`, only as an argument for a parameter with `Hold::Edit` or `Hold::EditRun`.
    /// The called function changes the place itself. For a run the place can be an array or a
    /// part, and the type of the expression is `List<T>` also then. With `init`, which exists
    /// only in an example, the place is a hidden variable that first gets this value.
    Edit { place: Place, init: Option<ExprId> },
    /// `call?`. The operand is always a `Call`. `frees` is for the error.
    Try { call: ExprId, frees: Vec<OwnPath> },
    /// `call` is always a `Call`. The arms cover all its errors. `frees` is for the
    /// call that does not fail: what an arm takes is gone after all ways.
    Catch { call: ExprId, arms: Vec<TExprArm>, frees: Vec<OwnPath> },
    Match { scrutinee: ExprId, arms: Vec<TExprArm> },
    /// The value of a case that fails. It holds a `TStmtKind::Fail`, so that each stage
    /// has one place for a `fail`. No value comes from it, and its type is that of the
    /// other cases.
    Fail(StmtId),
    /// An expression with a mistake that has its report. Holds the checked
    /// parts, so the rules still see the calls inside. Never in a program that
    /// `check_types` returns, so later stages can treat it as unreachable.
    Hole(Vec<ExprId>),
}

#[derive(Clone, Copy, Debug)]
pub struct FieldValue {
    pub field: u32,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub struct TExprArm {
    pub pat: TPattern,
    pub value: ExprId,
    pub span: Span,
    /// After the value is made. In a contract also names with `Hold::Look` whose value
    /// may end here: a report must not show them after that.
    pub frees: Vec<OwnPath>,
}

/// Arms are tried in order, and at most one of them matches a given value
/// before `Wildcard`, which is always last.
#[derive(Clone, Debug)]
pub struct TPattern {
    pub kind: TPatternKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TPatternKind {
    Wildcard,
    Int(i64),
    Bool(bool),
    /// For a text or a part of one.
    Text(String),
    /// `id` is an index into `Program::enums`. In a `catch` the arms can belong
    /// to different error types.
    Variant { id: u32, variant: u32, binds: Vec<Bind> },
    /// Two or more of the others, without `Wildcard` and without `binds`. If the `match`
    /// or `catch` owns the value, the whole value ends at the start of the case.
    Or(Vec<TPattern>),
}

impl TPattern {
    /// The patterns between the `|`, or only this one.
    pub fn sides(&self) -> &[TPattern] {
        match &self.kind {
            TPatternKind::Or(sides) => sides,
            _ => std::slice::from_ref(self),
        }
    }
}

/// Gives a local the value of one field of the variant: a copy of a plain one, and an
/// owned one as `Local::hold` says. Fields can be left out. If the `match` or `catch`
/// owns the value, an owned field without a name ends at the start of the case, and for
/// `Wildcard` the whole value does. The tree has no list for that.
#[derive(Clone, Copy, Debug)]
pub struct Bind {
    pub field: u32,
    pub local: LocalId,
}

impl Program {
    /// The declared function whose source holds this place. They are in source order, and only
    /// functions hold expressions, so the last name before the place is it.
    pub fn function_at(&self, span: Span) -> Option<u32> {
        self.funcs[..self.declared as usize].partition_point(|f| f.span.start <= span.start).checked_sub(1).map(|i| i as u32)
    }

    /// Where the name of each declared function stands, by `full_name`. Its places in a `Kept`
    /// count from there.
    pub fn function_starts(&self) -> HashMap<Cow<'_, str>, u32> {
        self.funcs[..self.declared as usize].iter().map(|f| (self.full_name(f), f.span.start)).collect()
    }

    /// The name of a function that no other function of the program has. The bare name if
    /// there is only one file.
    pub fn full_name<'p>(&'p self, func: &'p Func) -> Cow<'p, str> {
        if self.files.len() < 2 {
            return Cow::Borrowed(&func.name);
        }
        Cow::Owned(format!("{}.{}", self.path_at(func.span.start), func.name))
    }

    /// The function that starts the program: `main` of the start file. A `main` of another
    /// file is a function that nobody calls.
    pub fn main(&self) -> Option<usize> {
        self.start_functions().map(|f| f as usize).find(|f| self.funcs[*f].name == "main")
    }

    /// The declared functions of the start file, which is the last one.
    pub fn start_functions(&self) -> std::ops::Range<u32> {
        let first = self.files.last().map_or(0, |f| f.start);
        self.funcs[..self.declared as usize].partition_point(|f| f.span.start < first) as u32..self.declared
    }

    // ------------------------------------------------------------ files

    /// The index of the file with this place.
    pub fn file_at(&self, at: u32) -> u32 {
        self.files.partition_point(|f| f.start <= at).saturating_sub(1) as u32
    }

    /// The path of the file with this place, without `.vet`, or nothing for a tree without files.
    pub fn path_at(&self, at: u32) -> &str {
        self.files.get(self.file_at(at) as usize).map_or("", |f| f.path())
    }

    /// The name of something that is declared at `span`, as it is written in the file
    /// `viewer`: `Token` there, `lexer.Token` where `lexer` is used, and `text/lexer.Token` where
    /// it is not. Nobody can write the last one, and `complete_fix` puts a right one in its place.
    pub fn name_for(&self, viewer: u32, span: Span, name: &str) -> String {
        // `Option` is declared nowhere.
        if self.files.len() < 2 || span.start == span.end || self.file_at(span.start) == viewer {
            return name.to_string();
        }
        format!("{}.{name}", self.file_for(viewer, self.file_at(span.start)))
    }

    /// The name of the file `file` in the file `viewer`: what stands before the `.` there. A
    /// value can have a type from a file that is not used here. Then it is the path, also if its
    /// last part would be clear. Else the text would depend on the names of all files behind this
    /// one, and `skip.rs` takes the C text of a file from the index without a look at those.
    fn file_for(&self, viewer: u32, file: u32) -> &str {
        let found = self.files[viewer as usize].uses.iter().find(|u| u.file == Some(file));
        found.map_or(self.files[file as usize].path(), |u| &u.prefix)
    }

    /// This file and all that it uses, also through others, in the order of the program. A fix
    /// for a file may look only at these. Else it would depend on who uses the file, and
    /// `remember.rs` could give an old one.
    fn needs(&self, file: u32) -> Vec<u32> {
        let mut near = vec![file];
        let mut seen = HashSet::from([file]);
        while let Some(f) = near.pop() {
            near.extend(self.files[f as usize].uses.iter().filter_map(|u| u.file).filter(|f| seen.insert(*f)));
        }
        let mut all: Vec<u32> = seen.into_iter().collect();
        all.sort_unstable();
        all
    }

    /// The fix for the file `viewer`, with a `use` line for each name in it from a file that is
    /// not used there. Without the line the fix would be the next mistake.
    pub fn complete_fix(&self, viewer: u32, mut fix: String) -> String {
        if self.files.len() < 2 || !fix.contains('.') || fix.contains(AT_THE_TOP) {
            return fix;
        }
        let uses = &self.files[viewer as usize].uses;
        let mut own = self.text_of_file(viewer).to_string();
        let mut lines = vec![];
        for file in self.needs(viewer) {
            let path = self.files[file as usize].path();
            // `util` can also be the whole path of a file next to the start file. In this fix it
            // means the file that the `use` line names.
            if file == viewer || uses.iter().any(|u| u.file == Some(file) || u.prefix == path) || !fix.contains(path) {
                continue;
            }
            let shown = format!("{path}.");
            let is_start = |at: usize| !fix[..at].ends_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '/'));
            // A type or a constant, or a function in a `requires`. `c.size` can be a field.
            let is_name = |at: usize| {
                let rest = &fix[at + shown.len()..];
                rest.starts_with(char::is_uppercase) || rest.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_').starts_with('(')
            };
            let places: Vec<usize> = fix.match_indices(&shown).map(|(at, _)| at).filter(|at| is_start(*at) && is_name(*at)).collect();
            if places.is_empty() {
                continue;
            }
            let (line, prefix) = add_line(&self.path_from(viewer, file), &own);
            for at in places.into_iter().rev() {
                fix.replace_range(at..at + shown.len() - 1, &prefix);
            }
            // The next line cannot have the same name.
            own.push_str(&format!("\n{line}"));
            lines.push(format!("`{line}`"));
        }
        if !lines.is_empty() {
            fix.push_str(&format!(", and add {}{AT_THE_TOP}", lines.join(" and ")));
        }
        fix
    }

    /// The fix that writes the name `inside` of the file `file` in the file `viewer`.
    pub fn write_name(&self, viewer: u32, file: u32, inside: &str) -> String {
        if let Some(u) = self.files[viewer as usize].uses.iter().find(|u| u.file == Some(file)) {
            return format!("write `{}.{inside}`", u.prefix);
        }
        let (line, prefix) = add_line(&self.path_from(viewer, file), self.text_of_file(viewer));
        format!("write `{prefix}.{inside}`, and add `{line}`{AT_THE_TOP}")
    }

    pub fn text_of_file(&self, file: u32) -> &str {
        let end = self.files.get(file as usize + 1).map_or(self.text.len(), |f| f.start as usize);
        &self.text[self.files[file as usize].start as usize..end]
    }

    /// The path of `file` for a `use` line in the file `from`.
    fn path_from(&self, from: u32, file: u32) -> String {
        let parts = |f: u32| self.files[f as usize].path().split('/').collect::<Vec<_>>();
        let (from, to) = (parts(from), parts(file));
        let same = from.iter().zip(&to).take(from.len().min(to.len()) - 1).take_while(|(a, b)| a == b).count();
        "../".repeat(from.len() - 1 - same) + &to[same..].join("/")
    }

    /// The expressions of the function at this place, in the order of the tree. To search all
    /// expressions for each bug took a third of the time of `vet check` for 100,000 lines.
    pub fn exprs_near(&self, at: Span) -> impl Iterator<Item = (ExprId, &TExpr)> {
        let ids = self.function_at(at).map_or(0..0, |f| self.funcs[f as usize].exprs.clone());
        ids.map(|id| (id, &self.exprs[id as usize]))
    }

    /// The same for the statements.
    pub fn stmts_near(&self, at: Span) -> impl Iterator<Item = (StmtId, &TStmt)> {
        let ids = self.function_at(at).map_or(0..0, |f| self.funcs[f as usize].stmts.clone());
        ids.map(|id| (id, &self.stmts[id as usize]))
    }

    /// The constant whose name stands at this place, and the name as it is written there.
    /// Nothing else can have its name.
    pub fn const_at(&self, span: Span) -> Option<(&str, &Const)> {
        let name = self.text.get(span.start as usize..span.end as usize)?;
        self.const_named(name, span).map(|c| (name, c))
    }

    /// The constant that this name means in the file with the place `at`.
    pub fn const_named(&self, name: &str, at: Span) -> Option<&Const> {
        let mut file = self.file_at(at.start) as usize;
        let mut own = name;
        if let (Some((prefix, inside)), true) = (name.split_once('.'), self.files.len() > 1) {
            let (prefix, inside) = (prefix.trim_end(), inside.trim_start());
            file = self.files[file].uses.iter().find(|u| u.prefix == prefix)?.file? as usize;
            own = inside;
        }
        self.const_names.get(file)?.get(own).map(|i| &self.consts[*i])
    }

    /// Whether a value of this type has memory of its own, so that it is moved or
    /// looked at and never copied silently. False for `UNKNOWN`.
    pub fn is_owned(&self, ty: TyId) -> bool {
        self.owned.get(ty as usize).is_some_and(|o| *o)
    }

    /// Whether the expression makes a value that has no owner yet, so that the position
    /// where it stands can keep it. A variable and a field, an element, a part or an entry of any
    /// value do not. A `match` that looks at a made value owns its fields.
    pub fn makes_value(&self, id: ExprId) -> bool {
        let e = &self.exprs[id as usize];
        match e.kind {
            TExprKind::Local(_) | TExprKind::Result | TExprKind::Old(_) => false,
            TExprKind::Field { .. } | TExprKind::Index { .. } | TExprKind::Key { .. } | TExprKind::Part { .. } => false,
            _ => !self.looks_into_map(id),
        }
    }

    /// Whether this is a `get` whose result looks at a value inside the map.
    pub fn looks_into_map(&self, id: ExprId) -> bool {
        let e = &self.exprs[id as usize];
        matches!(e.kind, TExprKind::Builtin { func: Builtin::Get, .. }) && self.is_owned(e.ty)
    }

    /// The types of the keys and of the values, if this is a map.
    pub fn map_parts(&self, ty: TyId) -> Option<(TyId, TyId)> {
        match self.types.get(ty as usize) {
            Some(Ty::Map { key, value }) => Some((*key, *value)),
            _ => None,
        }
    }

    /// The limit that a `Builtin::From` with this type asks about.
    pub(crate) fn asked_limit(&self, option: TyId) -> &LimitDef {
        self.copy_of(option).and_then(|c| self.limit(c.args[0])).expect("`from` gives an `Option` of a limited type")
    }

    /// The limit of this type, if it is a limited one.
    pub fn limit(&self, ty: TyId) -> Option<&LimitDef> {
        match self.types.get(ty as usize) {
            Some(Ty::Limited(i)) => Some(&self.limits[*i as usize]),
            _ => None,
        }
    }

    /// Whether a map can have keys of this type.
    pub fn is_key(&self, ty: TyId) -> bool {
        match self.types.get(ty as usize) {
            Some(Ty::Int | Ty::Bool | Ty::Text | Ty::Limited(_)) => true,
            Some(Ty::Enum(e)) => self.enums[*e as usize].variants.iter().all(|v| v.fields.is_empty()),
            Some(Ty::Struct(s)) => self.structs[*s as usize].fields.iter().all(|f| self.is_key(f.ty)),
            _ => false,
        }
    }

    /// The type of the elements, if this is a list.
    pub fn list_elem(&self, ty: TyId) -> Option<TyId> {
        match self.types.get(ty as usize) {
            Some(Ty::List { elem }) => Some(*elem),
            _ => None,
        }
    }

    /// The type of the elements of a list or an array.
    pub fn elem(&self, ty: TyId) -> Option<TyId> {
        match self.types.get(ty as usize) {
            Some(Ty::List { elem } | Ty::Array { elem, .. }) => Some(*elem),
            _ => None,
        }
    }

    /// The type that a parameter has in the source.
    pub fn param_type_name(&self, param: &Local) -> String {
        match self.list_elem(param.ty).filter(|_| param.hold == Hold::EditRun) {
            Some(elem) => format!("[{}]", self.type_name(elem)),
            None => self.type_name(param.ty),
        }
    }

    /// The type of the value in a place. `locals` are those of its function.
    pub fn place_ty(&self, locals: &[Local], place: &Place) -> TyId {
        place.steps.last().map_or(locals[place.local as usize].ty, |s| s.ty)
    }

    /// The declaration with type parameters that this type is a copy of, and its types.
    pub fn copy_of(&self, ty: TyId) -> Option<&CopyOf> {
        match *self.types.get(ty as usize)? {
            Ty::Struct(s) => self.structs[s as usize].copy_of.as_ref(),
            Ty::Enum(e) => self.enums[e as usize].copy_of.as_ref(),
            _ => None,
        }
    }

    /// This type and each type inside it, once. Two types can hold the same one, so a walk
    /// without this memory can take a time that doubles with each level.
    pub(crate) fn inside(&self, ty: TyId) -> Vec<TyId> {
        let mut out = vec![ty];
        let mut seen = HashSet::from([ty]);
        let mut next = 0;
        while let Some(ty) = out.get(next) {
            let parts = self.parts_of(*ty);
            out.extend(parts.into_iter().filter(|part| seen.insert(*part)));
            next += 1;
        }
        out
    }

    /// The types of the elements or fields of this type.
    pub(crate) fn parts_of(&self, ty: TyId) -> Vec<TyId> {
        match self.types.get(ty as usize) {
            Some(Ty::Array { elem, .. } | Ty::List { elem }) => vec![*elem],
            Some(Ty::Map { key, value }) => vec![*key, *value],
            Some(Ty::Struct(s)) => self.structs[*s as usize].fields.iter().map(|f| f.ty).collect(),
            Some(Ty::Enum(e) | Ty::Error(e)) => self.enums[*e as usize].variants.iter().flat_map(|v| &v.fields).map(|f| f.ty).collect(),
            _ => vec![],
        }
    }

    /// The parameters that this type holds, as indexes into `Program::params`.
    pub fn params_in(&self, ty: TyId) -> Vec<u32> {
        self.inside(ty).into_iter().filter_map(|ty| if let Some(Ty::Param(i)) = self.types.get(ty as usize) { Some(*i) } else { None }).collect()
    }

    /// Whether this type counts as owned only because a type parameter of a function can be.
    pub fn can_be_owned(&self, ty: TyId) -> bool {
        self.is_owned(ty) && !self.inside(ty).iter().any(|ty| matches!(self.types.get(*ty as usize), Some(Ty::Text | Ty::List { .. } | Ty::Map { .. })))
    }

    /// Whether a value of this type can have a list or a map inside, so that the type does not
    /// limit its size. No type contains itself, so this ends.
    pub fn can_grow(&self, ty: TyId) -> bool {
        let any = |fields: &[FieldDef]| fields.iter().any(|f| self.can_grow(f.ty));
        match self.types[ty as usize] {
            Ty::List { .. } | Ty::Map { .. } => true,
            Ty::Array { elem, .. } => self.can_grow(elem),
            Ty::Struct(s) => any(&self.structs[s as usize].fields),
            Ty::Enum(e) | Ty::Error(e) => self.enums[e as usize].variants.iter().any(|v| any(&v.fields)),
            _ => false,
        }
    }

    /// A field of a type that is a struct.
    pub fn field(&self, ty: TyId, field: u32) -> &FieldDef {
        let Ty::Struct(s) = self.types[ty as usize] else { unreachable!("only a struct has fields") };
        &self.structs[s as usize].fields[field as usize]
    }

    /// The type as written in the source of the `viewer`, for messages.
    pub fn type_name(&self, ty: TyId) -> String {
        if self.files.len() < 2 {
            return self.stored_type_name(ty);
        }
        let mut out = String::new();
        self.write_type_name(ty, &mut out);
        out
    }

    fn write_type_name(&self, ty: TyId, out: &mut String) {
        let (name, span) = match self.types.get(ty as usize) {
            Some(Ty::Array { elem, len }) => {
                out.push('[');
                self.write_type_name(*elem, out);
                return out.push_str(&format!("; {len}]"));
            }
            Some(Ty::List { elem }) => {
                out.push_str("List<");
                self.write_type_name(*elem, out);
                return out.push('>');
            }
            Some(Ty::Map { key, value }) => {
                out.push_str("Map<");
                self.write_type_name(*key, out);
                out.push_str(", ");
                self.write_type_name(*value, out);
                return out.push('>');
            }
            Some(Ty::Struct(i)) => (self.structs[*i as usize].plain_name(), self.structs[*i as usize].span),
            Some(Ty::Enum(i) | Ty::Error(i)) => (self.enums[*i as usize].plain_name(), self.enums[*i as usize].span),
            Some(Ty::Limited(i)) => (&self.limits[*i as usize].name[..], self.limits[*i as usize].span),
            _ => return out.push_str(&self.stored_type_name(ty)),
        };
        let name = self.name_for(self.viewer, span, name);
        let Some(copy) = self.copy_of(ty) else { return out.push_str(&name) };
        let mut types = String::new();
        for arg in &copy.args {
            if !types.is_empty() {
                types.push_str(", ");
            }
            self.write_type_name(*arg, &mut types);
            // Each level can double the text, and nobody sees the rest of it.
            if types.chars().count() > MAX_NAME {
                break;
            }
        }
        out.push_str(&with_types(&name, &types));
    }

    /// The type without the files of its names. It is the same for every viewer.
    pub fn stored_type_name(&self, ty: TyId) -> String {
        match self.types.get(ty as usize) {
            None => "unknown".to_string(),
            Some(Ty::Int) => "Int".to_string(),
            Some(Ty::Float) => "Float".to_string(),
            Some(Ty::Bool) => "Bool".to_string(),
            Some(Ty::Text) => "Text".to_string(),
            Some(Ty::Unit) => "nothing".to_string(),
            Some(Ty::Array { elem, len }) => format!("[{}; {len}]", self.stored_type_name(*elem)),
            Some(Ty::List { elem }) => format!("List<{}>", self.stored_type_name(*elem)),
            Some(Ty::Map { key, value }) => format!("Map<{}, {}>", self.stored_type_name(*key), self.stored_type_name(*value)),
            Some(Ty::Struct(i)) => self.structs[*i as usize].name.clone(),
            Some(Ty::Enum(i)) | Some(Ty::Error(i)) => self.enums[*i as usize].name.clone(),
            Some(Ty::Param(i)) => self.params[*i as usize].name.clone(),
            Some(Ty::Limited(i)) => self.limits[*i as usize].name.clone(),
        }
    }
}
