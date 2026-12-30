// The constants of a program: calculates the value of each `const`, and gives a use of its
// name the same tree as the value written at that place.
//
// A part of the type checker of `types.rs`, which calls `declare_consts` after all names are
// declared, and `constant` for each use. So the later stages, the ownership and both engines
// see only literals. `Program::const_at` finds the name again: reports show a constant with
// its value, and `inputs.rs` asks whether it was written as a character.
//
// - The calculation has the rules of a running program: `Int` overflow and division by zero
//   are errors, here at the constant.
// - A constant whose value has a mistake is `None` in `Checker::consts`, so its uses get no
//   second report.
// - The parser has checked the form of the names (`right_const_name` there).

use crate::ast::*;
use crate::lexer::Span;
use crate::typed::{Const, TExprKind, TyId, BOOL, FLOAT, INT, TEXT};
use crate::types::{similar, Checker, Sym};

/// How far the calculation of a constant is.
#[derive(Clone, Copy, PartialEq)]
enum State {
    Open,
    Running,
    Done,
}

/// The value of a constant and whether it is written as a character.
type Value = (TExprKind, bool);

pub(crate) fn type_of(value: &TExprKind) -> TyId {
    match value {
        TExprKind::Int(_) => INT,
        TExprKind::Float(_) => FLOAT,
        TExprKind::Bool(_) => BOOL,
        TExprKind::Text(_) => TEXT,
        _ => unreachable!("a constant has one of four types"),
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn declare_consts(&mut self) {
        let decls: Vec<&'a ConstDecl> = self.ast.items.iter().filter_map(|i| if let Item::Const(c) = i { Some(c) } else { None }).collect();
        let mut states = vec![State::Open; decls.len()];
        self.consts = vec![None; decls.len()];
        for i in 0..decls.len() {
            self.calculate_const(i, &decls, &mut states);
        }
        self.p.consts = self.consts.iter().flatten().cloned().collect();
    }

    fn calculate_const(&mut self, i: usize, decls: &[&'a ConstDecl], states: &mut [State]) {
        if states[i] != State::Open {
            return;
        }
        states[i] = State::Running;
        let value = self.const_value(decls[i].value, decls, states);
        self.consts[i] = value.map(|(value, is_char)| Const { name: decls[i].name.name.clone(), value, is_char });
        states[i] = State::Done;
    }

    /// The value of this expression, or `None` after a report.
    fn const_value(&mut self, id: ExprId, decls: &[&'a ConstDecl], states: &mut [State]) -> Option<Value> {
        let e = &self.ast.exprs[id as usize];
        let at = e.span;
        let value = match &e.kind {
            ExprKind::Int(n) => TExprKind::Int(self.int(false, *n, at)?),
            ExprKind::Char(c) => return Some((TExprKind::Int(*c as i64), true)),
            ExprKind::Float(f) => TExprKind::Float(*f),
            ExprKind::Bool(b) => TExprKind::Bool(*b),
            ExprKind::Text(t) => TExprKind::Text(t.clone()),
            ExprKind::Name(n) => {
                let Some(Sym::Const(i)) = self.sym(n) else {
                    let names = decls.iter().map(|d| d.name.name.as_str());
                    self.report("C002", format!("unknown constant `{n}`"), at, similar(n, names));
                    return None;
                };
                if states[i as usize] == State::Running {
                    self.report("C013", format!("the constant `{n}` needs its own value"), at, None);
                    return None;
                }
                self.calculate_const(i as usize, decls, states);
                return self.consts[i as usize].clone().map(|c| (c.value, c.is_char));
            }
            ExprKind::Unary { op: UnOp::Neg, operand } => {
                if let ExprKind::Int(n) = self.ast.exprs[*operand as usize].kind {
                    return Some((TExprKind::Int(self.int(true, n, at)?), false));
                }
                match self.const_value(*operand, decls, states)?.0 {
                    TExprKind::Int(n) => TExprKind::Int(self.fitting(n.checked_neg(), at)?),
                    TExprKind::Float(f) => TExprKind::Float(-f),
                    other => {
                        self.report("C003", format!("`-` needs a number, found `{}`", self.p.type_name(type_of(&other))), at, None);
                        return None;
                    }
                }
            }
            ExprKind::Binary { op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem), lhs, rhs } => {
                let (lhs, rhs) = (self.const_value(*lhs, decls, states), self.const_value(*rhs, decls, states));
                self.const_result(*op, &lhs?.0, &rhs?.0, at)?
            }
            _ => {
                let message = "a constant is a number, a character, a text, `true` or `false`, or arithmetic with them and other constants";
                self.report("C001", message.to_string(), at, Some("write a function that returns the value".to_string()));
                return None;
            }
        };
        Some((value, false))
    }

    fn const_result(&mut self, op: BinOp, lhs: &TExprKind, rhs: &TExprKind, at: Span) -> Option<TExprKind> {
        match (lhs, rhs) {
            (TExprKind::Int(_), TExprKind::Int(0)) if matches!(op, BinOp::Div | BinOp::Rem) => {
                self.report("C003", "division by zero".to_string(), at, None);
                None
            }
            (TExprKind::Int(a), TExprKind::Int(b)) => {
                let n = match op {
                    BinOp::Add => a.checked_add(*b),
                    BinOp::Sub => a.checked_sub(*b),
                    BinOp::Mul => a.checked_mul(*b),
                    BinOp::Div => a.checked_div(*b),
                    _ => a.checked_rem(*b),
                };
                self.fitting(n, at).map(TExprKind::Int)
            }
            (TExprKind::Float(a), TExprKind::Float(b)) if op != BinOp::Rem => {
                let f = match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    BinOp::Mul => a * b,
                    _ => a / b,
                };
                // No literal means these, so no stage behind this one can write them.
                if !f.is_finite() {
                    self.report("C003", "a constant must be a finite number".to_string(), at, None);
                    return None;
                }
                Some(TExprKind::Float(f))
            }
            _ => {
                let needs = if op == BinOp::Rem { "two `Int` numbers" } else { "two numbers of the same type" };
                let [a, b] = [lhs, rhs].map(|v| self.p.type_name(type_of(v)));
                self.report("C003", format!("`{}` needs {needs}, found `{a}` and `{b}`", op.symbol()), at, None);
                None
            }
        }
    }

    fn fitting(&mut self, n: Option<i64>, at: Span) -> Option<i64> {
        if n.is_none() {
            self.report("C003", "overflow: this does not fit in an `Int`".to_string(), at, None);
        }
        n
    }

    /// The constant with this name where only one can stand: the length of an array and a
    /// pattern. `None` after a report, here or at the constant.
    pub(crate) fn constant(&mut self, name: &str, at: Span) -> Option<Const> {
        if let Some(Sym::Const(i)) = self.sym(name) {
            return self.consts[i as usize].clone();
        }
        let names = self.p.consts.iter().map(|c| c.name.as_str());
        self.report("C002", format!("unknown constant `{name}`"), at, similar(name, names));
        None
    }

    /// The length of an array. `None` after a report.
    pub(crate) fn length(&mut self, len: &ArrayLen) -> Option<u64> {
        let name = match len {
            ArrayLen::Number(n) => return Some(*n),
            ArrayLen::Const(name) => name,
        };
        match self.constant(&name.name, name.span)?.value {
            TExprKind::Int(n) if n >= 1 => return Some(n as u64),
            // As the parser says it for a number.
            TExprKind::Int(_) => self.report("C001", "an array needs at least one element".to_string(), name.span, None),
            value => {
                let ty = self.p.type_name(type_of(&value));
                self.report("C003", format!("the length of an array is an `Int`, and `{}` is a `{ty}`", name.name), name.span, None);
            }
        }
        None
    }

    /// The literal pattern that means the same as this constant.
    pub(crate) fn const_pattern(&mut self, name: &str, at: Span) -> Option<PatternKind> {
        let c = self.constant(name, at)?;
        Some(match c.value {
            TExprKind::Int(n) if c.is_char => PatternKind::Char(n as u32),
            TExprKind::Int(n) => PatternKind::Int { negative: n < 0, magnitude: n.unsigned_abs() },
            TExprKind::Bool(b) => PatternKind::Bool(b),
            TExprKind::Text(t) => PatternKind::Text(t),
            _ => {
                self.report("C003", "a pattern cannot be a `Float`".to_string(), at, None);
                return None;
            }
        })
    }
}
