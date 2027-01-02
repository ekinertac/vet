// Syntax tree: the shape of a parsed Vet program, with every fact the source
// holds that a later stage may need (visibility, clause order, `debug`, the
// `fails` and `prints` forms of `example`, comments with positions).
//
// Built by: `parser.rs`. Read by: the formatter (Task 3, prints the tree back
// to code), the type checker (Task 4) and `dump` (tests).
// Depends on: `lexer.rs` for `Span` and `Comment`.
//
// Constraints:
// - Expressions and statements live in `Ast::exprs` and `Ast::stmts` and refer
//   to each other by index, so the code can be ported to Vet later. Types live
//   in `Ast::types` the same way. Patterns nest only one level deep (`1 | 2`), so they stay by value.
// - Parentheses have no node. The shape of the tree is the grouping, so the
//   formatter must add parentheses from operator precedence (see `BinOp::prec`).
// - Integer literals hold a u64 magnitude. `-9223372036854775808` is
//   `Unary(Neg, Int(9223372036854775808))`; the parser never folds the sign.
//   The type checker decides whether a literal fits an `Int` (R004/C003).
// - `Name.Variant` is NOT a separate node. A dotted path in an expression is
//   always `Field { base: Name(..), name }`. Only the type checker knows if
//   `Name` is a variable (field access) or a type (enum or error variant), so it
//   resolves this. The exception is a struct literal: `Name { .. }` and
//   `Name.Variant { .. }` are `StructLit` with a path of one or two names,
//   because the braces settle what they are. Both keep the types of
//   `Name<Int> { .. }`. Without braces, `Option<Int>.None` is a `Field` whose base is a
//   `TypedName`, which stands nowhere else.
// - Calls are by plain name only: `Call { callee, .. }`. There are no methods. An output
//   function of another language keeps its whole name, such as `println!` or
//   `console.error`, because its fix needs types. No function can have such a name, so the
//   type checker always refuses the call.
// - Clauses of a function keep the order they were written in, so a stage can
//   report or print them as written. The parser already reports a wrong order
//   (C014).
// - A name of another file is one name with a dot in it, `lexer.Token`, in each place where
//   a name can stand. The parser knows the names of the files from the `use` lines, so
//   `lexer.Kind.Word` is a `Field` whose base is the name `lexer.Kind`.
// - A tree can hold all files of a program one after the other. `files.rs` makes it.
//   `comments` and `line_starts` are for the formatter, so only `parse` fills them.

use crate::files::File;
use crate::lexer::{Comment, Span};
use std::collections::HashSet;

pub type ExprId = u32;
pub type StmtId = u32;
pub type TypeId = u32;

#[derive(Clone, Debug, Default)]
pub struct Ast {
    pub items: Vec<Item>,
    pub exprs: Vec<Expr>,
    pub types: Vec<Type>,
    pub stmts: Vec<Stmt>,
    /// All `//` comments, in source order.
    pub comments: Vec<Comment>,
    /// Byte offset where each source line starts (the first is 0). The formatter
    /// uses this to see which comments sit on the same line as code and where
    /// the source had blank lines.
    pub line_starts: Vec<u32>,
    /// The whole source text. The type checker hands it to `Program::text`, so a
    /// runtime bug can name its operands as they were written.
    pub text: String,
    /// In the order of `items` and `text`. One entry for a program with one file.
    pub files: Vec<File>,
    /// The functions without their body and examples, by the place of their name. Only
    /// `skip.rs` asks for such, in files that did not change. The body here is then empty.
    pub stubs: HashSet<u32>,
    /// Those of them that wait for keys (`Func::waits`), which only the missing body shows.
    pub stubs_that_wait: HashSet<u32>,
    /// A function in a file that did not change waits for keys, maybe one that is not here at all.
    /// A fix for the whole program needs that.
    pub waits_elsewhere: bool,
}

impl Ast {
    /// 1-based source line of a byte offset. 0 when `line_starts` is empty.
    pub fn line_of(&self, pos: u32) -> u32 {
        self.line_starts.partition_point(|s| *s <= pos) as u32
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

// ---------------------------------------------------------------- items

#[derive(Clone, Debug)]
pub enum Item {
    Struct(StructDecl),
    Enum(EnumDecl),
    /// An `error` declaration has the shape of an enum.
    Error(EnumDecl),
    Fn(FnDecl),
    Const(ConstDecl),
    /// `type Month = Int where ..;`
    Limit(LimitDecl),
    Use(UseDecl),
}

impl Item {
    /// What it declares. A `use` line declares nothing.
    pub fn name(&self) -> Option<&str> {
        match self {
            Item::Use(_) => None,
            Item::Const(c) => Some(&c.name.name),
            Item::Limit(l) => Some(&l.name.name),
            Item::Struct(s) => Some(&s.name.name),
            Item::Enum(e) | Item::Error(e) => Some(&e.name.name),
            Item::Fn(f) => Some(&f.name.name),
        }
    }

    /// From its first word to its last `}` or `;`.
    pub fn span(&self) -> Span {
        match self {
            Item::Use(u) => u.span,
            Item::Const(c) => c.span,
            Item::Limit(l) => l.span,
            Item::Struct(s) => s.span,
            Item::Enum(e) | Item::Error(e) => e.span,
            Item::Fn(f) => f.span,
        }
    }
}

/// `use text/words as w;`, before all other items of its file. `File::uses` has the same lines
/// with the files that they name.
#[derive(Clone, Debug)]
pub struct UseDecl {
    pub path: String,
    pub alias: Option<String>,
    pub span: Span,
}

/// `const LIMIT = 100;`. The value can be any expression here: `consts.rs` calculates it.
#[derive(Clone, Debug)]
pub struct ConstDecl {
    pub is_pub: bool,
    pub name: Ident,
    pub value: ExprId,
    pub span: Span,
}

/// `type Month = Int where self >= 1 && self <= 12;`. The condition can be any expression here, with
/// `self` as a name, and the base any type: `limits.rs` checks both.
#[derive(Clone, Debug)]
pub struct LimitDecl {
    pub is_pub: bool,
    pub name: Ident,
    pub base: TypeId,
    pub condition: ExprId,
    pub span: Span,
}

/// The length in `[Int; 3]` and `[0; SIZE]`.
#[derive(Clone, Debug)]
pub enum ArrayLen {
    /// At least 1.
    Number(u64),
    Const(Ident),
}

impl std::fmt::Display for ArrayLen {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            ArrayLen::Number(n) => write!(f, "{n}"),
            ArrayLen::Const(name) => write!(f, "{}", name.name),
        }
    }
}

#[derive(Clone, Debug)]
pub struct StructDecl {
    pub is_pub: bool,
    pub name: Ident,
    /// The `A` and `B` of `struct Pair<A, B>`. Empty without `<..>`: the parser refuses
    /// `struct Pair<>`.
    pub type_params: Vec<Ident>,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumDecl {
    pub is_pub: bool,
    pub name: Ident,
    /// As in `StructDecl`. Always empty for an `error`.
    pub type_params: Vec<Ident>,
    pub variants: Vec<VariantDecl>,
    pub span: Span,
}

/// `fields` is empty for a plain variant. The parser refuses `Name {}`, so an
/// empty list always means "no braces".
#[derive(Clone, Debug)]
pub struct VariantDecl {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub is_pub: bool,
    pub name: Ident,
    /// As in `StructDecl`.
    pub type_params: Vec<Ident>,
    pub params: Vec<Param>,
    /// `None` when there is no `->`.
    pub ret: Option<TypeId>,
    /// In the order written.
    pub clauses: Vec<Clause>,
    pub body: Block,
    pub span: Span,
}

/// How a function uses a parameter. `None` stands for no word: a plain value is copied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    None,
    Read,
    Edit,
    Take,
}

impl Mode {
    /// The word in the source, empty for `None`.
    pub fn word(self) -> &'static str {
        match self {
            Mode::None => "",
            Mode::Read => "read",
            Mode::Edit => "edit",
            Mode::Take => "take",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Param {
    pub mode: Mode,
    pub name: Ident,
    pub ty: TypeId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Clause {
    /// The type parameters of the function and their abilities, at least one: `T` and
    /// `Order`. Both are only names here, and `copies.rs` checks them.
    Where { bounds: Vec<(Ident, Ident)>, span: Span },
    Effects { names: Vec<Ident>, span: Span },
    Errors { names: Vec<Ident>, span: Span },
    Requires { debug: bool, expr: ExprId, span: Span },
    Ensures { debug: bool, expr: ExprId, span: Span },
    /// The parser refuses `output` together with `fails`.
    Example { expr: ExprId, fails: Option<VariantPath>, output: Option<Output>, span: Span },
}

/// `prints "b\n" prints_error ""`: what an `example` of `main` expects on the two outputs.
/// At least one of the texts is there. A missing one is not compared.
#[derive(Clone, Debug, PartialEq)]
pub struct Output {
    pub prints: Option<String>,
    pub prints_error: Option<String>,
    pub span: Span,
}

pub const PRINTS: &str = "prints";
pub const PRINTS_ERROR: &str = "prints_error";

impl Output {
    /// The word that comes first.
    pub fn word(&self) -> &'static str {
        if self.prints.is_some() { PRINTS } else { PRINTS_ERROR }
    }
}

impl Clause {
    pub fn span(&self) -> Span {
        match self {
            Clause::Where { span, .. }
            | Clause::Effects { span, .. }
            | Clause::Errors { span, .. }
            | Clause::Requires { span, .. }
            | Clause::Ensures { span, .. }
            | Clause::Example { span, .. } => *span,
        }
    }
}

/// `MathError.Empty`: an enum or error name and one of its variants.
#[derive(Clone, Debug, PartialEq)]
pub struct VariantPath {
    pub ty: Ident,
    pub variant: Ident,
    pub span: Span,
}

// ---------------------------------------------------------------- types

#[derive(Clone, Debug)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    /// `Int`, a struct, `List<Int>`. The checker resolves the name. `args` is empty
    /// without `<..>`: the parser refuses `List<>`.
    Named { name: String, args: Vec<TypeId> },
    /// `[T; N]`. `len` is the number literal as written, never 0.
    Array { elem: TypeId, len: ArrayLen },
    /// `[T]`, a run of elements whose number only the caller knows. Stands only directly
    /// behind the name of an `edit` parameter.
    Run(TypeId),
}

// ---------------------------------------------------------------- statements

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<StmtId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    /// `let` (`is_var` false) or `var`. There is no type annotation: types are inferred.
    Let { is_var: bool, name: Ident, init: ExprId },
    /// `target` is a `Name`, `Field` or `Index` expression (checked by the parser).
    Assign { target: ExprId, value: ExprId },
    /// A call, possibly followed by `?` or `catch`, used as a statement.
    Expr(ExprId),
    If { cond: ExprId, then: Block, otherwise: Option<Else> },
    While { cond: ExprId, body: Block },
    /// `for var in start..end`
    For { var: Ident, start: ExprId, end: ExprId, body: Block },
    /// `for var in items`
    ForEach { var: Ident, items: ExprId, body: Block },
    /// A `match` statement: every arm has a block.
    Match { scrutinee: ExprId, arms: Vec<StmtArm> },
    Return(Option<ExprId>),
    /// `fail Error.Variant;` or `fail Error.Variant { .. };`
    Fail(ExprId),
    Break,
    Continue,
}

#[derive(Clone, Debug)]
pub enum Else {
    Block(Block),
    /// `else if ..`: the statement is a `StmtKind::If`.
    If(StmtId),
}

#[derive(Clone, Debug)]
pub struct StmtArm {
    pub pat: Pattern,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ExprArm {
    pub pat: Pattern,
    pub value: ExprId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PatternKind {
    Wildcard,
    /// `negative` is true for `-5`. The magnitude is kept as written.
    Int { negative: bool, magnitude: u64 },
    Bool(bool),
    /// The number of the character in `'c'`.
    Char(u32),
    Text(String),
    /// A constant, such as `LIMIT`. It never binds a new name.
    Const(String),
    /// `Shape.Circle`, `Shape.Circle { radius }` or `Shape.Circle { radius: r }`.
    Variant { path: VariantPath, fields: Vec<PatternField> },
    /// `1 | 2`: two or more of the others. None is a `_` or an `Or`, and none has fields,
    /// because the names of a case must have a value whichever pattern fits.
    Or(Vec<Pattern>),
}

/// A field in a pattern, and the local that it binds. `{ radius }` has the same name
/// two times, and so has `{ radius: radius }`: the formatter writes the short form.
#[derive(Clone, Debug)]
pub struct PatternField {
    pub field: Ident,
    pub name: Ident,
}

// ---------------------------------------------------------------- expressions

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Or, And,
    Eq, Ne, Lt, Le, Gt, Ge,
    Add, Sub, Mul, Div, Rem,
}

impl BinOp {
    /// Binding strength, higher binds tighter. Comparisons share one level and
    /// do not chain. The formatter uses this to decide where parentheses go.
    pub fn prec(self) -> u8 {
        match self {
            BinOp::Or => 1,
            BinOp::And => 2,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
            BinOp::Add | BinOp::Sub => 4,
            BinOp::Mul | BinOp::Div | BinOp::Rem => 5,
        }
    }

    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Or => "||", BinOp::And => "&&",
            BinOp::Eq => "==", BinOp::Ne => "!=", BinOp::Lt => "<",
            BinOp::Le => "<=", BinOp::Gt => ">", BinOp::Ge => ">=",
            BinOp::Add => "+", BinOp::Sub => "-",
            BinOp::Mul => "*", BinOp::Div => "/", BinOp::Rem => "%",
        }
    }
}

impl UnOp {
    pub fn symbol(self) -> &'static str {
        match self {
            UnOp::Neg => "-",
            UnOp::Not => "!",
        }
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(u64),
    Float(f64),
    Bool(bool),
    /// Only valid as an argument of `print`; the checker enforces it.
    Text(String),
    /// The number of the character in `'c'`. Not an `Int`, so the formatter can write
    /// the character again.
    Char(u32),
    Name(String),
    /// `Option<Int>`. Stands only as the base of a `Field`: `Option<Int>.None`.
    TypedName { name: Ident, args: Vec<TypeId> },
    /// `take x` or `take x.a.b`. The operand is always a `Name` or a `Field` of one.
    Take(ExprId),
    /// `edit x`. Stands only as an argument of a call. The operand is any expression,
    /// because an example can write `edit [1, 2]`; the type checker looks at it.
    Edit(ExprId),
    /// `end=""` of Python. Stands only as an argument of `print`. The type checker always
    /// refuses it, and it is here because its fix needs types.
    Named { name: Ident, value: ExprId },
    /// `[a, b, c]`, never empty.
    Array(Vec<ExprId>),
    /// `list [a, b]` or `list<Int> []`. `elem` is the type between `<` and `>`.
    List { elem: Option<TypeId>, items: Vec<ExprId> },
    /// `list [value; count]` or `list<Int> [value; count]`.
    ListRepeat { elem: Option<TypeId>, value: ExprId, count: ExprId },
    /// `map [k: v, l: w]` or `map<Text, Int> []`. `types` are those between `<` and `>`, and
    /// `entries` has each key and then its value.
    Map { types: Option<(TypeId, TypeId)>, entries: Vec<ExprId> },
    /// `[elem; len]`, `len` is never 0.
    Repeat { elem: ExprId, len: ArrayLen },
    /// `Name { .. }` (path of one name) or `Name.Variant { .. }` (two names). `args`
    /// holds the types of `Option<Int>.Some { .. }` and is empty without `<..>`.
    StructLit { path: Vec<Ident>, args: Vec<TypeId>, fields: Vec<FieldInit> },
    Unary { op: UnOp, operand: ExprId },
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId },
    /// `base.name`. Also the form of `Name.Variant`; see the file header.
    Field { base: ExprId, name: Ident },
    Index { base: ExprId, index: ExprId },
    /// `base[from..to]`. The parser refuses a `[` or a `.` after it.
    Part { base: ExprId, from: ExprId, to: ExprId },
    Call { callee: Ident, args: Vec<ExprId> },
    /// `operand?`
    Try(ExprId),
    /// `call catch { Pat => value, .. }`
    Catch { call: ExprId, arms: Vec<ExprArm> },
    /// `match x { Pat => value, .. }` as a value.
    Match { scrutinee: ExprId, arms: Vec<ExprArm> },
    /// `fail e`, only as the whole value of an `ExprArm`.
    Fail(ExprId),
}

#[derive(Clone, Debug)]
pub struct FieldInit {
    pub name: Ident,
    pub value: ExprId,
    pub span: Span,
}
