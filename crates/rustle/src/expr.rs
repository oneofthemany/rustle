//! Bitvector expressions, shared by every architecture. Booleans are 1 bit wide.

use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bin {
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    /// Unsigned. Division by zero gives all ones, as in SMT-LIB.
    Udiv,
    /// Shifts by at least the width give 0, or copies of the sign for `Ashr`, as in SMT-LIB.
    Shl,
    Lshr,
    Ashr,
    Eq,
    Ult,
    Slt,
}

/// What a node is. The crate reads it, in `ints`; only this module builds it.
#[derive(Debug)]
pub(crate) enum Op {
    Var(String),
    Const(u128),
    Not(E),
    Bin(Bin, E, E),
    Ite(E, E, E),
    Extract(u32, E),
    Zext(E),
    Sext(E),
    /// The high bits, then the low ones.
    Concat(E, E),
    /// An unknown function of one argument, such as what memory holds at an address.
    App(String, E),
}

#[derive(Debug)]
struct Node {
    op: Op,
    width: u32,
    /// The same for all that are built the same way. Others may share it by accident.
    hash: u64,
}

/// A shared, immutable expression.
#[derive(Clone, Debug)]
pub struct E(Rc<Node>);

/// Values of variables by name, and of functions by `applied(name, argument)`.
pub type Env = HashMap<String, u128>;

pub fn applied(name: &str, argument: u128) -> String {
    format!("{name}({argument:x})")
}

/// SMT-LIB text, and what to ask for to learn the values that make it true.
pub struct Smt {
    pub text: String,
    pub vars: Vec<String>,
    /// Functions, with the names that the text gives their argument and result.
    pub apps: Vec<(String, String, String)>,
}

fn mask(width: u32) -> u128 {
    if width == 128 { u128::MAX } else { (1 << width) - 1 }
}

fn signed(value: u128, width: u32) -> i128 {
    let shift = 128 - width;
    ((value << shift) as i128) >> shift
}

fn eval_bin(op: Bin, a: u128, b: u128, w: u32) -> u128 {
    let big = b >= w as u128;
    let r = match op {
        Bin::And => a & b,
        Bin::Or => a | b,
        Bin::Xor => a ^ b,
        Bin::Add => a.wrapping_add(b),
        Bin::Sub => a.wrapping_sub(b),
        Bin::Mul => a.wrapping_mul(b),
        Bin::Udiv => a.checked_div(b).unwrap_or(u128::MAX),
        Bin::Shl => if big { 0 } else { a << b },
        Bin::Lshr => if big { 0 } else { a >> b },
        Bin::Ashr => (signed(a, w) >> b.min(w as u128 - 1)) as u128,
        Bin::Eq => return (a == b) as u128,
        Bin::Ult => return (a < b) as u128,
        Bin::Slt => return (signed(a, w) < signed(b, w)) as u128,
    };
    r & mask(w)
}

fn hash(op: &Op, width: u32) -> u64 {
    let mix = |h: u64, v: u64| (h ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(29);
    let name = |tag, n: &str| n.bytes().fold(tag, |h, b| mix(h, b as u64));
    let h = match op {
        Op::Var(n) => name(1, n),
        Op::Const(c) => mix(mix(2, *c as u64), (*c >> 64) as u64),
        Op::Not(a) => mix(3, a.0.hash),
        Op::Bin(f, a, b) => mix(mix(mix(4, *f as u64), a.0.hash), b.0.hash),
        Op::Ite(c, a, b) => mix(mix(mix(5, c.0.hash), a.0.hash), b.0.hash),
        Op::Extract(lo, a) => mix(mix(6, *lo as u64), a.0.hash),
        Op::Zext(a) => mix(7, a.0.hash),
        Op::Sext(a) => mix(8, a.0.hash),
        Op::Concat(a, b) => mix(mix(9, a.0.hash), b.0.hash),
        Op::App(f, a) => mix(name(10, f), a.0.hash),
    };
    mix(h, width as u64)
}

impl E {
    /// Builds a node, folding it if its operands are constants.
    fn new(op: Op, width: u32) -> E {
        assert!((1..=128).contains(&width), "bad width {width}");
        let foldable = match &op {
            Op::Var(_) | Op::Const(_) => false,
            Op::Not(a) | Op::Extract(_, a) | Op::Zext(a) | Op::Sext(a) => a.as_const().is_some(),
            Op::Bin(_, a, b) | Op::Concat(a, b) => a.as_const().is_some() && b.as_const().is_some(),
            Op::App(..) => false,
            Op::Ite(c, a, b) => match c.as_const() {
                Some(1) => return a.clone(),
                Some(_) => return b.clone(),
                None => false,
            },
        };
        let hash = hash(&op, width);
        let e = E(Rc::new(Node { op, width, hash }));
        if foldable {
            let value = e.eval(&Env::new()).expect("constants have values");
            return E::konst(value, width);
        }
        e
    }

    pub fn var(name: impl Into<String>, width: u32) -> E {
        E::new(Op::Var(name.into()), width)
    }
    pub fn konst(value: u128, width: u32) -> E {
        E::new(Op::Const(value & mask(width)), width)
    }
    pub fn app(name: &str, argument: &E, width: u32) -> E {
        E::new(Op::App(name.into(), argument.clone()), width)
    }
    pub fn bool(value: bool) -> E {
        E::konst(value as u128, 1)
    }

    pub fn width(&self) -> u32 {
        self.0.width
    }
    pub fn as_const(&self) -> Option<u128> {
        if let Op::Const(v) = self.0.op { Some(v) } else { None }
    }

    /// Whether both are the same node, which is stricter than being equal.
    pub fn is_same(&self, other: &E) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
    /// The variable's name and the signed constant, if this is a 64-bit variable plus a constant.
    pub fn as_any_var_plus(&self) -> Option<(&str, i64)> {
        let (x, c) = self.split_sum();
        match &x?.0.op {
            Op::Var(name) if self.width() == 64 => Some((name, c as i64)),
            _ => None,
        }
    }
    /// The signed constant `c` if this is the 64-bit variable `name` plus `c`.
    pub fn as_var_plus(&self, name: &str) -> Option<i64> {
        let is_base = |e: &E| matches!(&e.0.op, Op::Var(n) if n == name);
        match &self.0.op {
            Op::Bin(Bin::Add, x, c) if self.width() == 64 && is_base(x) => c.as_const().map(|c| c as i64),
            _ => is_base(self).then_some(0),
        }
    }

    /// Whether both are built the same way, so they are equal. Gives up on large ones.
    pub fn same(&self, other: &E) -> bool {
        fn go(a: &E, b: &E, fuel: &mut u32) -> bool {
            if a.is_same(b) { return true }
            if *fuel == 0 || a.width() != b.width() || a.0.hash != b.0.hash { return false }
            *fuel -= 1;
            match (&a.0.op, &b.0.op) {
                (Op::Var(x), Op::Var(y)) => x == y,
                (Op::Const(x), Op::Const(y)) => x == y,
                (Op::Not(x), Op::Not(y)) | (Op::Zext(x), Op::Zext(y)) | (Op::Sext(x), Op::Sext(y)) => go(x, y, fuel),
                (Op::Extract(i, x), Op::Extract(j, y)) => i == j && go(x, y, fuel),
                (Op::App(f, x), Op::App(g, y)) => f == g && go(x, y, fuel),
                (Op::Bin(f, x, y), Op::Bin(g, z, w)) => f == g && go(x, z, fuel) && go(y, w, fuel),
                (Op::Concat(x, y), Op::Concat(z, w)) => go(x, z, fuel) && go(y, w, fuel),
                (Op::Ite(c, x, y), Op::Ite(d, z, w)) => go(c, d, fuel) && go(x, z, fuel) && go(y, w, fuel),
                _ => false,
            }
        }
        go(self, other, &mut 200)
    }
    /// Adds `times` times the terms of this sum to `terms`. Works modulo `2^width`.
    fn collect_terms(&self, times: u128, terms: &mut Vec<(E, u128)>, constant: &mut u128) {
        let w = self.width();
        // Sums of sums can get out of hand.
        if terms.len() < 200 {
            match &self.0.op {
                Op::Const(c) => {
                    *constant = constant.wrapping_add(c.wrapping_mul(times));
                    return;
                }
                Op::Bin(Bin::Add, a, b) => {
                    a.collect_terms(times, terms, constant);
                    return b.collect_terms(times, terms, constant);
                }
                Op::Bin(Bin::Sub, a, b) => {
                    a.collect_terms(times, terms, constant);
                    return b.collect_terms(times.wrapping_neg(), terms, constant);
                }
                Op::Bin(Bin::Shl, a, by) if by.as_const().is_some_and(|by| by < w as u128) => {
                    return a.collect_terms(times << by.as_const().unwrap(), terms, constant);
                }
                Op::Bin(Bin::Mul, a, by) if by.as_const().is_some() => {
                    return a.collect_terms(times.wrapping_mul(by.as_const().unwrap()), terms, constant);
                }
                // The low bits of a sum are the sum of the low bits.
                Op::Extract(0, x) => {
                    if let Op::Bin(op @ (Bin::Add | Bin::Sub), a, b) = &x.0.op {
                        let times_b = if *op == Bin::Add { times } else { times.wrapping_neg() };
                        a.low(w).collect_terms(times, terms, constant);
                        return b.low(w).collect_terms(times_b, terms, constant);
                    }
                }
                _ => {}
            }
        }
        terms.push((self.clone(), times));
    }

    /// The terms of this sum, each once, with how often it occurs, and the constant.
    fn merged_terms(&self) -> (Vec<(E, u128)>, u128) {
        let (mut terms, mut constant) = (vec![], 0);
        self.collect_terms(1, &mut terms, &mut constant);
        terms.sort_by_key(|(e, _)| e.0.hash);
        let mut merged: Vec<(E, u128)> = vec![];
        for (e, times) in terms {
            let earlier = merged.iter_mut().rev().take_while(|(o, _)| o.0.hash == e.0.hash).find(|(o, _)| o.same(&e));
            match earlier {
                Some((_, all)) => *all = all.wrapping_add(times),
                None => merged.push((e, times)),
            }
        }
        (merged, constant)
    }

    /// An equal expression that doesn't depend on the order in which a sum was added up, and
    /// has no terms that cancel. Solvers find this hard.
    pub fn tidy_sum(&self) -> E {
        let (merged, constant) = self.merged_terms();
        E::sum(merged, constant, self.width())
    }

    /// `x` and `r < 2^by` such that this is `(x << by) + r`, if it is a sum where that is easy
    /// to see. The upper `by` bits of `x` mean nothing.
    pub fn unshift(&self, by: u32) -> Option<(E, u32)> {
        let w = self.width();
        let (merged, constant) = self.merged_terms();
        let shifted = |times: u128| (signed(times & mask(w), w) >> by) as u128;
        if merged.iter().any(|(_, times)| times & mask(by) != 0) {
            return None;
        }
        let merged = merged.into_iter().map(|(e, times)| (e, shifted(times))).collect();
        Some((E::sum(merged, shifted(constant), w), (constant & mask(by)) as u32))
    }

    fn sum(merged: Vec<(E, u128)>, constant: u128, w: u32) -> E {
        let mut sum = E::konst(0, w);
        for (e, times) in merged {
            let (plus, minus) = (times & mask(w), times.wrapping_neg() & mask(w));
            let negative = minus < plus;
            let left = if negative { minus } else { plus };
            for by in (0..w).filter(|by| left >> by & 1 == 1) {
                let part = e.shift(Bin::Shl, by);
                sum = if negative { sum.sub(&part) } else { sum.add(&part) };
            }
        }
        sum.add(&E::konst(constant, w))
    }

    /// `self == other`, where sums are compared whatever their order.
    pub fn equals(&self, other: &E) -> E {
        match (&self.0.op, &other.0.op) {
            (Op::Zext(a), Op::Zext(b)) if a.width() == b.width() => a.equals(b),
            (Op::Concat(a, b), Op::Concat(c, d)) if b.width() == d.width() => a.equals(c).and(&b.equals(d)),
            _ => self.tidy_sum().eq(&other.tidy_sum()),
        }
    }

    /// Splits off the constant of a sum.
    fn split_sum(&self) -> (Option<&E>, u128) {
        match &self.0.op {
            Op::Const(c) => (None, *c),
            Op::Bin(Bin::Add, x, c) if c.as_const().is_some() => (Some(x), c.as_const().unwrap()),
            _ => (Some(self), 0),
        }
    }

    /// `t` and `c`, if this is `(x << t) + c`.
    fn split_shifted(&self) -> Option<(u128, u128)> {
        let (Some(x), c) = self.split_sum() else { return None };
        match &x.0.op {
            Op::Bin(Bin::Shl, _, t) => t.as_const().filter(|t| *t < self.width() as u128).map(|t| (t, c)),
            _ => None,
        }
    }
    /// `y`, if this is `y >> by`, and `y` is `(x << t) + c` with `t` at least `by`.
    fn shifted_right_by(&self, by: u128) -> Option<&E> {
        match &self.0.op {
            Op::Bin(Bin::Lshr, y, s) if s.as_const() == Some(by) => {
                y.split_shifted().filter(|(t, _)| by <= *t).map(|_| y)
            }
            _ => None,
        }
    }

    pub fn bin(&self, op: Bin, rhs: &E) -> E {
        assert_eq!(self.width(), rhs.width(), "operands of {op:?} differ in width");
        // Keep sums as `x + constant`, which is how stack addresses are recognized.
        match (op, self.as_const(), rhs.as_const()) {
            (Bin::Add, None, Some(0)) => return self.clone(),
            (Bin::Add, Some(_), None) => return rhs.add(self),
            (Bin::Add, None, Some(c)) => {
                if let Op::Bin(Bin::Add, x, d) = &self.0.op
                    && let Some(d) = d.as_const()
                {
                    return x.add(&E::konst(c.wrapping_add(d), self.width()));
                }
            }
            (Bin::Add, None, None) => {
                let ((x, c), (y, d)) = (self.split_sum(), rhs.split_sum());
                if c != 0 || d != 0 {
                    return x.unwrap().add(y.unwrap()).add(&E::konst(c.wrapping_add(d), self.width()));
                }
            }
            (Bin::Sub, None, Some(c)) => return self.add(&E::konst(c.wrapping_neg(), self.width())),
            (Bin::Sub, None, None) => {
                let ((x, c), (y, d)) = (self.split_sum(), rhs.split_sum());
                let (x, y, rest) = (x.unwrap(), y.unwrap(), E::konst(c.wrapping_sub(d), self.width()));
                if x.same(y) {
                    return rest;
                }
                // `(a + b) - a` is `b`.
                if let Op::Bin(Bin::Add, a, b) = &x.0.op {
                    if a.same(y) { return b.add(&rest) }
                    if b.same(y) { return a.add(&rest) }
                }
            }
            // The low `t` bits of `(x << t) + c` are those of `c`.
            (Bin::Mul, Some(_), None) => return rhs.bin(op, self),
            (Bin::Mul, None, Some(0)) => return rhs.clone(),
            (Bin::Mul, None, Some(c)) if c.is_power_of_two() => return self.shift(Bin::Shl, c.ilog2()),
            (Bin::Udiv, None, Some(c)) if c.is_power_of_two() => return self.shift(Bin::Lshr, c.ilog2()),
            (Bin::And, None, Some(low)) if self.split_shifted().is_some_and(|(t, _)| low >> t == 0) => {
                return E::konst(self.split_shifted().unwrap().1 & low, self.width());
            }
            // `(y >> by) << by` clears the low bits of `y`.
            (Bin::Shl, None, Some(by)) if self.shifted_right_by(by).is_some() => {
                let y = self.shifted_right_by(by).unwrap();
                let (x, c) = y.split_sum();
                return x.unwrap().add(&E::konst(c >> by << by, self.width()));
            }
            // `(x + c) << by` is `(x << by) + (c << by)`, so that addresses of elements look alike.
            (Bin::Shl, None, Some(by)) if by > 0 && by < self.width() as u128 => {
                if let (Some(x), c @ 1..) = self.split_sum() {
                    return x.bin(op, rhs).add(&E::konst(c << by, self.width()));
                }
            }
            (Bin::And, _, Some(0)) | (Bin::And, Some(0), _) => return E::konst(0, self.width()),
            (Bin::And, _, Some(c)) if c == mask(self.width()) => return self.clone(),
            (Bin::And, Some(c), _) if c == mask(self.width()) => return rhs.clone(),
            (Bin::Or | Bin::Xor | Bin::Shl | Bin::Lshr | Bin::Ashr, _, Some(0)) => return self.clone(),
            (Bin::Or | Bin::Xor, Some(0), _) => return rhs.clone(),
            // Written as a not, it can be asked about in integers.
            (Bin::Xor, _, Some(c)) if c == mask(self.width()) => return self.not(),
            (Bin::Xor, Some(c), _) if c == mask(self.width()) => return rhs.not(),
            (Bin::Eq, None, None) if self.same(rhs) => return E::bool(true),
            (Bin::Xor, None, None) if self.same(rhs) => return E::konst(0, self.width()),
            (Bin::And | Bin::Or, None, None) if self.same(rhs) => return self.clone(),
            (Bin::Ult | Bin::Slt, None, None) if self.same(rhs) => return E::bool(false),
            _ => {}
        }
        let width = if matches!(op, Bin::Eq | Bin::Ult | Bin::Slt) { 1 } else { self.width() };
        E::new(Op::Bin(op, self.clone(), rhs.clone()), width)
    }
    pub fn and(&self, b: &E) -> E { self.bin(Bin::And, b) }
    pub fn or(&self, b: &E) -> E { self.bin(Bin::Or, b) }
    pub fn xor(&self, b: &E) -> E { self.bin(Bin::Xor, b) }
    pub fn add(&self, b: &E) -> E { self.bin(Bin::Add, b) }
    pub fn sub(&self, b: &E) -> E { self.bin(Bin::Sub, b) }
    pub fn eq(&self, b: &E) -> E { self.bin(Bin::Eq, b) }
    pub fn ult(&self, b: &E) -> E { self.bin(Bin::Ult, b) }
    pub fn slt(&self, b: &E) -> E { self.bin(Bin::Slt, b) }
    /// Shifts by a constant.
    pub fn shift(&self, op: Bin, by: u32) -> E {
        self.bin(op, &E::konst(by as u128, self.width()))
    }
    pub fn not(&self) -> E {
        E::new(Op::Not(self.clone()), self.width())
    }
    /// `self` (1 bit wide) picks between `a` and `b`.
    pub fn ite(&self, a: &E, b: &E) -> E {
        assert_eq!((self.width(), a.width()), (1, b.width()));
        E::new(Op::Ite(self.clone(), a.clone(), b.clone()), a.width())
    }
    /// The `width` bits that start at bit `lo`.
    pub fn bits(&self, lo: u32, width: u32) -> E {
        assert!(lo + width <= self.width());
        if width == self.width() { return self.clone() }
        match &self.0.op {
            Op::Extract(at, x) => return x.bits(at + lo, width),
            Op::Concat(_, x) if lo + width <= x.width() => return x.bits(lo, width),
            Op::Concat(x, y) if lo >= y.width() => return x.bits(lo - y.width(), width),
            Op::Concat(x, y) => {
                let low = y.width() - lo;
                return x.bits(0, width - low).concat(&y.bits(lo, low));
            }
            Op::Zext(x) | Op::Sext(x) if lo + width <= x.width() => return x.bits(lo, width),
            Op::Zext(x) if lo >= x.width() => return E::konst(0, width),
            _ => {}
        }
        E::new(Op::Extract(lo, self.clone()), width)
    }
    /// `self` as the high bits, and `low`.
    pub fn concat(&self, low: &E) -> E {
        let width = self.width() + low.width();
        // Neighbouring parts of one value join up again.
        if let (Op::Extract(i, x), Op::Extract(j, y)) = (&self.0.op, &low.0.op)
            && *i == j + low.width()
            && x.same(y)
        {
            return x.bits(*j, width);
        }
        E::new(Op::Concat(self.clone(), low.clone()), width)
    }
    /// Whether `self` holds or `then` does.
    pub fn implies(&self, then: &E) -> E {
        self.not().or(then)
    }
    pub fn bit(&self, i: u32) -> E { self.bits(i, 1) }
    pub fn low(&self, width: u32) -> E { self.bits(0, width) }
    pub fn msb(&self) -> E { self.bit(self.width() - 1) }
    pub fn is_zero(&self) -> E { self.eq(&E::konst(0, self.width())) }
    pub fn zext(&self, width: u32) -> E {
        assert!(width >= self.width());
        if width == self.width() { self.clone() } else { E::new(Op::Zext(self.clone()), width) }
    }
    pub fn sext(&self, width: u32) -> E {
        assert!(width >= self.width());
        if width == self.width() { self.clone() } else { E::new(Op::Sext(self.clone()), width) }
    }
    pub fn ror(&self, by: u32) -> E {
        let by = by % self.width();
        if by == 0 { return self.clone() }
        self.shift(Bin::Lshr, by).or(&self.shift(Bin::Shl, self.width() - by))
    }

    fn children(&self) -> Vec<&E> {
        match &self.0.op {
            Op::Var(_) | Op::Const(_) => vec![],
            Op::Not(a) | Op::Extract(_, a) | Op::Zext(a) | Op::Sext(a) | Op::App(_, a) => vec![a],
            Op::Bin(_, a, b) | Op::Concat(a, b) => vec![a, b],
            Op::Ite(c, a, b) => vec![c, a, b],
        }
    }

    /// Every distinct node, operands first.
    /// Each node once, operands before what uses them.
    pub(crate) fn nodes(&self) -> Vec<E> {
        Self::nodes_of(std::slice::from_ref(self))
    }
    /// What this node is.
    pub(crate) fn op(&self) -> &Op {
        &self.0.op
    }
    /// The same for this node and its copies, and different for every other node alive.
    pub(crate) fn key(&self) -> usize {
        Rc::as_ptr(&self.0) as usize
    }
    fn nodes_of(all: &[E]) -> Vec<E> {
        fn visit(e: &E, seen: &mut HashMap<*const Node, ()>, out: &mut Vec<E>) {
            if seen.insert(Rc::as_ptr(&e.0), ()).is_none() {
                e.children().into_iter().for_each(|c| visit(c, seen, out));
                out.push(e.clone());
            }
        }
        let (mut seen, mut out) = (HashMap::new(), vec![]);
        all.iter().for_each(|e| visit(e, &mut seen, &mut out));
        out
    }

    /// The same for all that are built the same way. Others may share it by accident.
    pub fn hash(&self) -> u64 {
        self.0.hash
    }

    /// Whether both are built the same way, compared node by node.
    pub fn is_built_like(&self, other: &E) -> bool {
        fn visit(a: &E, b: &E, seen: &mut HashSet<(usize, usize)>) -> bool {
            if a.is_same(b) || seen.contains(&(a.key(), b.key())) {
                return true;
            }
            let alike = match (&a.0.op, &b.0.op) {
                (Op::Var(a), Op::Var(b)) | (Op::App(a, _), Op::App(b, _)) => a == b,
                (Op::Const(a), Op::Const(b)) => a == b,
                (Op::Bin(a, ..), Op::Bin(b, ..)) => a == b,
                (Op::Extract(a, _), Op::Extract(b, _)) => a == b,
                (Op::Not(_), Op::Not(_)) | (Op::Ite(..), Op::Ite(..)) | (Op::Concat(..), Op::Concat(..)) => true,
                (Op::Zext(_), Op::Zext(_)) | (Op::Sext(_), Op::Sext(_)) => true,
                _ => false,
            };
            let alike = alike
                && (a.width(), a.hash()) == (b.width(), b.hash())
                && a.children().into_iter().zip(b.children()).all(|(a, b)| visit(a, b, seen));
            if alike {
                seen.insert((a.key(), b.key()));
            }
            alike
        }
        visit(self, other, &mut HashSet::new())
    }

    /// Whether any variable's name satisfies `test`.
    pub fn mentions(&self, test: impl Fn(&str) -> bool) -> bool {
        self.nodes().iter().any(|e| matches!(&e.0.op, Op::Var(name) if test(name)))
    }

    /// If the high bits are a variable whose name satisfies `test`, how many are below it.
    pub fn garbage_above(&self, test: impl Fn(&str) -> bool) -> Option<u32> {
        match &self.0.op {
            Op::Concat(high, low) if matches!(&high.0.op, Op::Var(name) if test(name)) => Some(low.width()),
            _ => None,
        }
    }

    /// Replaces each variable for which `value` has something, and what is known in `env`.
    fn rebuild(&self, value: impl Fn(&str, u32) -> Option<E>, env: &Env) -> E {
        let mut new: HashMap<*const Node, E> = HashMap::new();
        for node in self.nodes() {
            let get = |e: &E| &new[&Rc::as_ptr(&e.0)];
            let w = node.width();
            let e = match &node.0.op {
                Op::Var(name) => value(name, w).unwrap_or_else(|| node.clone()),
                Op::Const(_) => node.clone(),
                Op::Not(a) => get(a).not(),
                Op::Bin(op, a, b) => get(a).bin(*op, get(b)),
                Op::Ite(c, a, b) => get(c).ite(get(a), get(b)),
                Op::Extract(lo, a) => get(a).bits(*lo, w),
                Op::Zext(a) => get(a).zext(w),
                Op::Sext(a) => get(a).sext(w),
                Op::Concat(a, b) => get(a).concat(get(b)),
                Op::App(f, a) => {
                    let known = get(a).as_const().and_then(|a| env.get(&applied(f, a)));
                    known.map_or_else(|| E::app(f, get(a), w), |v| E::konst(*v, w))
                }
            };
            new.insert(Rc::as_ptr(&node.0), e);
        }
        new.remove(&Rc::as_ptr(&self.0)).unwrap()
    }
    /// Puts `by` in place of the variable `name`.
    pub fn replace(&self, name: &str, by: &E) -> E {
        self.rebuild(|n, _| (n == name).then(|| by.clone()), &Env::new())
    }
    /// Puts in the values of `env`, and keeps what it doesn't know.
    pub fn assign(&self, env: &Env) -> E {
        self.rebuild(|n, w| env.get(n).map(|v| E::konst(*v, w)), env)
    }

    /// The value under `env`, or `None` if it depends on a variable that `env` lacks.
    pub fn eval(&self, env: &Env) -> Option<u128> {
        Self::eval_with(std::slice::from_ref(self), |name| env.get(name).copied())[0]
    }

    /// The value of each under `env`, after adding 0 to it for everything that it lacks.
    pub fn eval_filling(all: &[E], env: &mut Env) -> Vec<u128> {
        let values = Self::eval_with(all, |name| Some(*env.entry(name.to_string()).or_insert(0)));
        values.into_iter().map(|v| v.expect("everything has a value")).collect()
    }

    fn eval_with(all: &[E], mut known: impl FnMut(&str) -> Option<u128>) -> Vec<Option<u128>> {
        let mut values: HashMap<*const Node, Option<u128>> = HashMap::new();
        for node in Self::nodes_of(all) {
            let w = node.width();
            let get = |e: &E| values[&Rc::as_ptr(&e.0)];
            let value = match &node.0.op {
                Op::Var(name) => known(name).map(|v| v & mask(w)),
                Op::Const(v) => Some(*v),
                Op::Not(a) => get(a).map(|a| !a & mask(w)),
                Op::Bin(op, a, b) => get(a).zip(get(b)).map(|(x, y)| eval_bin(*op, x, y, a.width())),
                Op::Ite(c, a, b) => get(c).and_then(|c| if c == 1 { get(a) } else { get(b) }),
                Op::Extract(lo, a) => get(a).map(|a| (a >> lo) & mask(w)),
                Op::Zext(a) => get(a),
                Op::Sext(a) => get(a).map(|v| signed(v, a.width()) as u128 & mask(w)),
                Op::Concat(a, b) => get(a).zip(get(b)).map(|(x, y)| x << b.width() | y),
                Op::App(f, a) => get(a).and_then(|a| known(&applied(f, a))).map(|v| v & mask(w)),
            };
            values.insert(Rc::as_ptr(&node.0), value);
        }
        all.iter().map(|e| values[&Rc::as_ptr(&e.0)]).collect()
    }

    /// SMT-LIB that asserts this 1-bit expression.
    pub fn to_smt(&self) -> Smt {
        assert_eq!(self.width(), 1);
        let mut out = String::from("(set-logic QF_UFBV)\n");
        let mut names: HashMap<*const Node, String> = HashMap::new();
        let mut vars: Vec<String> = vec![];
        let mut apps: Vec<(String, String, String)> = vec![];
        // The name of each expression written so far, since many nodes are equal.
        let mut written: HashMap<(u32, String), String> = HashMap::new();
        for (i, node) in self.nodes().into_iter().enumerate() {
            let w = node.width();
            let name = |e: &E| names[&Rc::as_ptr(&e.0)].clone();
            // Z3 is faster if what is true or false is a Bool, not a vector of one bit.
            let is_bool = |e: &E| e.width() == 1 && !matches!(e.0.op, Op::Var(_) | Op::App(..));
            let n = |e: &E| if is_bool(e) { format!("(ite {} #b1 #b0)", name(e)) } else { name(e) };
            let truth = |e: &E| if is_bool(e) { name(e) } else { format!("(= {} #b1)", name(e)) };
            let sort = if is_bool(&node) { "Bool".to_string() } else { format!("(_ BitVec {w})") };
            let body = match &node.0.op {
                Op::Var(name) => {
                    // Two nodes may be the same variable. Its value is always a vector.
                    if !vars.contains(name) {
                        writeln!(out, "(declare-const {name} (_ BitVec {w}))").unwrap();
                        vars.push(name.clone());
                    }
                    names.insert(Rc::as_ptr(&node.0), name.clone());
                    continue;
                }
                Op::Const(v) if w == 1 => format!("{}", *v == 1),
                Op::Not(a) if w == 1 => format!("(not {})", truth(a)),
                Op::Bin(op @ (Bin::And | Bin::Or | Bin::Xor), a, b) if w == 1 => {
                    let f = match op {
                        Bin::And => "and",
                        Bin::Or => "or",
                        _ => "xor",
                    };
                    format!("({f} {} {})", truth(a), truth(b))
                }
                Op::Ite(c, a, b) if w == 1 => format!("(ite {} {} {})", truth(c), truth(a), truth(b)),
                Op::Const(v) => format!("(_ bv{v} {w})"),
                Op::Not(a) => format!("(bvnot {})", n(a)),
                Op::Bin(op, a, b) => {
                    let (a, b) = (n(a), n(b));
                    let f = match op {
                        Bin::And => "bvand",
                        Bin::Or => "bvor",
                        Bin::Xor => "bvxor",
                        Bin::Add => "bvadd",
                        Bin::Sub => "bvsub",
                        Bin::Mul => "bvmul",
                        Bin::Udiv => "bvudiv",
                        Bin::Shl => "bvshl",
                        Bin::Lshr => "bvlshr",
                        Bin::Ashr => "bvashr",
                        Bin::Eq => "=",
                        Bin::Ult => "bvult",
                        Bin::Slt => "bvslt",
                    };
                    match op {
                        // Others of one bit, such as a sum of two bits.
                        _ if w == 1 && !matches!(op, Bin::Eq | Bin::Ult | Bin::Slt) => format!("(= ({f} {a} {b}) #b1)"),
                        _ => format!("({f} {a} {b})"),
                    }
                }
                Op::Ite(c, a, b) => format!("(ite {} {} {})", truth(c), n(a), n(b)),
                Op::Extract(lo, a) if w == 1 => format!("(= ((_ extract {lo} {lo}) {}) #b1)", n(a)),
                Op::Extract(lo, a) => format!("((_ extract {} {lo}) {})", lo + w - 1, n(a)),
                Op::Zext(a) => format!("((_ zero_extend {}) {})", w - a.width(), n(a)),
                Op::Sext(a) => format!("((_ sign_extend {}) {})", w - a.width(), n(a)),
                Op::Concat(a, b) => format!("(concat {} {})", n(a), n(b)),
                Op::App(f, a) => {
                    let body = format!("({f} {})", n(a));
                    if !written.contains_key(&(w, body.clone())) {
                        if apps.iter().all(|(g, ..)| g != f) {
                            writeln!(out, "(declare-fun {f} ((_ BitVec {})) (_ BitVec {w}))", a.width()).unwrap();
                        }
                        apps.push((f.clone(), n(a), format!("n!{i}")));
                    }
                    body
                }
            };
            if let Some(name) = written.get(&(w, body.clone())) {
                names.insert(Rc::as_ptr(&node.0), name.clone());
                continue;
            }
            written.insert((w, body.clone()), format!("n!{i}"));
            writeln!(out, "(define-fun n!{i} () {sort} {body})").unwrap();
            names.insert(Rc::as_ptr(&node.0), format!("n!{i}"));
        }
        let name = &names[&Rc::as_ptr(&self.0)];
        match self.0.op {
            Op::Var(_) | Op::App(..) => writeln!(out, "(assert (= {name} #b1))"),
            _ => writeln!(out, "(assert {name})"),
        }
        .unwrap();
        Smt { text: out, vars, apps }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    const OPS: [Bin; 13] = [
        Bin::Mul, Bin::Udiv,
        Bin::And, Bin::Or, Bin::Xor, Bin::Add, Bin::Sub, Bin::Shl, Bin::Lshr, Bin::Ashr, Bin::Eq, Bin::Ult, Bin::Slt,
    ];

    /// Builds random expressions, whose simplification must not change their value. Many
    /// constants and few variables make the simplifications likely.
    #[test]
    fn simplification_keeps_the_value() {
        let seed = Cell::new(7u64);
        let random = |n: usize| {
            seed.set(seed.get().wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f));
            (seed.get() >> 33) as usize % n
        };
        let mut simplified = 0;
        for round in 0..200_000 {
            let w = [8, 64][round % 2];
            let env: Env = ["x", "y"].iter().map(|v| (v.to_string(), (random(1 << 30) as u128 * 0x1_0003_0005) & mask(w))).collect();
            // Expressions with the values that they should have.
            let mut pool: Vec<(E, u128)> = env.iter().map(|(n, v)| (E::var(n, w), *v)).collect();
            for _ in 0..5 {
                let c = [random(9) as u128, mask(w) - random(4) as u128][random(4) / 3];
                pool.push((E::konst(c, w), c));
            }
            for _ in 0..8 {
                let ((a, x), (b, y)) = (pool[random(pool.len())].clone(), pool[random(pool.len())].clone());
                let (e, want) = match random(8) {
                    0 => {
                        let lo = random(w as usize - 1) as u32;
                        let part = a.bits(lo, w - lo);
                        // The rest of `b` goes on top, or zeros or signs do.
                        let kept = x >> lo;
                        match (lo, random(3)) {
                            (0, _) | (_, 0) => (part.zext(w), kept),
                            (_, 1) => (part.sext(w), signed(kept, w - lo) as u128 & mask(w)),
                            _ => (b.low(lo).concat(&part), (y & mask(lo)) << (w - lo) | kept),
                        }
                    }
                    1 => (a.not(), !x & mask(w)),
                    _ => {
                        let op = OPS[random(OPS.len())];
                        (a.bin(op, &b).zext(w), eval_bin(op, x, y, w))
                    }
                };
                assert_eq!(e.eval(&env), Some(want), "{e:?} with {env:x?}");
                assert_eq!(e.tidy_sum().eval(&env), Some(want), "tidied {e:?} with {env:x?}");
                let half = e.low(w / 2).tidy_sum();
                assert_eq!(half.eval(&env), Some(want & mask(w / 2)), "the low half of {e:?} with {env:x?}");
                assert_eq!(e.equals(&a).eval(&env), Some((want == x) as u128), "{e:?} and {a:?} with {env:x?}");
                simplified += (e.nodes().len() < a.nodes().len()) as u32;
                pool.push((e, want));
            }
        }
        assert!(simplified > 10_000, "only {simplified} were simplified");
    }

    #[test]
    fn sums_in_any_order_are_the_same() {
        let v = |n: &str| E::var(n, 32);
        let one = v("a").add(&v("b")).add(&v("c").sub(&v("d"))).add(&E::konst(3, 32));
        let other = v("c").add(&E::konst(5, 32)).add(&v("b").sub(&v("d").add(&E::konst(2, 32)).sub(&v("a"))));
        assert_eq!(one.equals(&other).as_const(), Some(1));
        assert_eq!(one.sub(&v("a")).add(&v("a")).equals(&other).as_const(), Some(1));
        assert_eq!(one.equals(&other.add(&v("a"))).as_const(), None);
    }
}
