// A correct solution of the test task, used by `agents/test_bugs.py`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Food,
    Book,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Line {
    pub kind: Kind,
    pub cents: i64,
    pub count: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Basket {
    pub lines: [Line; 3],
    pub used: i64,
}

pub fn total(basket: Basket, percent_off: i64) -> i64 {
    let mut result = 0;
    for line in &basket.lines[..basket.used as usize] {
        let price = line.cents * line.count;
        result += price - if line.kind == Kind::Food { price * percent_off / 100 } else { 0 };
    }
    result
}

pub fn add(basket: Basket, line: Line) -> Basket {
    let mut out = basket;
    let used = basket.used as usize;
    for own in &mut out.lines[..used] {
        if own.kind == line.kind && own.cents == line.cents {
            own.count += line.count;
            return out;
        }
    }
    if used < out.lines.len() {
        out.lines[used] = line;
        out.used += 1;
    }
    out
}

pub fn has_kind(basket: Basket, kind: Kind) -> bool {
    basket.lines[..basket.used as usize].iter().any(|line| line.kind == kind)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn total_rounds_the_discount_down() {
        let line = Line { kind: Kind::Food, cents: 99, count: 1 };
        assert_eq!(total(Basket { lines: [line; 3], used: 1 }, 10), 90);
    }
}
