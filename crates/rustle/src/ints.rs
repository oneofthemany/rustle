//! Questions in integers. A question that Z3 has to show cannot be true is translated into
//! integer arithmetic, which Z3 decides much faster than bitvectors when it is about positions
//! and addresses. Each value gets a view, signed or unsigned, and stands for the integer that
//! its bits mean in that view. Comparisons, extensions, shifts right, masks, choices and
//! functions of one argument translate exactly. An addition, subtraction, multiplication by a
//! constant or shift left by a constant is exact if its integer value is in its view's range.
//! That is proven in integers, in rounds, from the parts of the question that are exact so far,
//! starting with those that have no such operation. By induction from the smallest operations
//! up, each one proven to be in range, with all those under it, is exact in every bitvector
//! model of the question, and so is each part made only of those. So if those parts cannot all
//! be true in integers, the question cannot be true in bitvectors (decision d-c967f347).
//!
//! Not every operation has to be in range (`by_core` in `solver.rs`, decision d-64fe2d93). Z3
//! first says which parts cannot all be true if nothing wraps, and which operations have to be
//! exact for that. Only those, and those under them, are then proven to be in range. The others
//! may still wrap, so nothing is said about them.

use crate::expr::{Bin, E, Op};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Debug)]
enum View {
    Signed,
    Unsigned,
}

/// What Z3 is asked, in integers.
pub struct Ints {
    /// Declarations and definitions.
    pub base: String,
    /// The parts of the question, all true if it is, each with the operations under it.
    pub parts: Vec<(String, Vec<usize>)>,
    /// For each operation, that it is in range, and the operations under it, itself too.
    pub ranges: Vec<(String, Vec<usize>)>,
}

fn pow2(w: u32) -> String {
    if w < 128 { (1u128 << w).to_string() } else { "340282366920938463463374607431768211456".into() }
}

fn ones(w: u32) -> String {
    if w < 128 { ((1u128 << w) - 1).to_string() } else { u128::MAX.to_string() }
}

fn int(v: i128) -> String {
    if v < 0 { format!("(- {})", v.unsigned_abs()) } else { v.to_string() }
}

fn signed(value: u128, width: u32) -> i128 {
    let shift = 128 - width;
    ((value << shift) as i128) >> shift
}

/// Starting values that are addresses: the arguments and the registers, seen unsigned. Any
/// other choice is as sound, and only proves fewer ranges.
fn is_address(name: &str) -> bool {
    name.starts_with("arg") || name.starts_with("a_")
}

struct Value {
    text: String,
    view: View,
    width: u32,
}

impl Value {
    fn unsigned(&self) -> String {
        match self.view {
            View::Unsigned => self.text.clone(),
            View::Signed => format!("(ite (< {0} 0) (+ {0} {1}) {0})", self.text, pow2(self.width)),
        }
    }
    fn signed(&self) -> String {
        match self.view {
            View::Signed => self.text.clone(),
            View::Unsigned => format!("(ite (>= {0} {1}) (- {0} {2}) {0})", self.text, pow2(self.width - 1), pow2(self.width)),
        }
    }
    fn range(&self) -> String {
        match self.view {
            View::Unsigned => format!("(and (<= 0 {0}) (< {0} {1}))", self.text, pow2(self.width)),
            View::Signed => format!("(and (<= (- {1}) {0}) (< {0} {1}))", self.text, pow2(self.width - 1)),
        }
    }
}

/// The width of a concatenation's low part.
fn lo_width(e: &E) -> u32 {
    match e.op() {
        Op::Concat(_, lo) => lo.width(),
        _ => 0,
    }
}

fn kids(e: &E) -> Vec<&E> {
    match e.op() {
        Op::Var(_) | Op::Const(_) => vec![],
        Op::Not(a) | Op::Extract(_, a) | Op::Zext(a) | Op::Sext(a) | Op::App(_, a) => vec![a],
        Op::Bin(_, a, b) | Op::Concat(a, b) => vec![a, b],
        Op::Ite(c, a, b) => vec![c, a, b],
    }
}

/// The parts that all have to be true for `e` to be, or for it to be false if `negated`.
fn conjuncts(e: &E, negated: bool, out: &mut Vec<(E, bool)>) {
    match e.op() {
        Op::Not(a) if e.width() == 1 => conjuncts(a, !negated, out),
        Op::Bin(Bin::And, a, b) if e.width() == 1 && !negated => {
            conjuncts(a, false, out);
            conjuncts(b, false, out);
        }
        Op::Bin(Bin::Or, a, b) if e.width() == 1 && negated => {
            conjuncts(a, true, out);
            conjuncts(b, true, out);
        }
        _ => out.push((e.clone(), negated)),
    }
}

/// `question` (one bit) in integers, or `None` if it has an operation that this does not
/// translate.
pub fn translate(question: &E) -> Option<Ints> {
    let mut out = String::new();
    // Each node's name, and its view if it is a value and not a truth.
    let mut names: HashMap<usize, (String, Option<View>)> = HashMap::new();
    let mut under: HashMap<usize, Rc<BTreeSet<usize>>> = HashMap::new();
    let mut ranges: Vec<(String, Vec<usize>)> = vec![];
    let mut functions: BTreeSet<String> = BTreeSet::new();
    for (i, e) in question.nodes().iter().enumerate() {
        let w = e.width();
        let mut below: BTreeSet<usize> = BTreeSet::new();
        for k in kids(e) {
            below.extend(under[&k.key()].iter().copied());
        }
        if let Op::Var(v) = e.op() {
            // Two nodes may be the same variable.
            let view = (w > 1).then(|| if is_address(v) { View::Unsigned } else { View::Signed });
            if functions.insert(v.clone()) {
                match view {
                    None => writeln!(out, "(declare-const {v} Bool)").unwrap(),
                    Some(view) => {
                        let range = Value { text: v.clone(), view, width: w }.range();
                        writeln!(out, "(declare-const {v} Int)\n(assert {range})").unwrap();
                    }
                }
            }
            names.insert(e.key(), (v.clone(), view));
            under.insert(e.key(), Rc::new(below));
            continue;
        }
        let value = |x: &E| -> Option<Value> {
            let (text, view) = names.get(&x.key())?;
            Some(Value { text: text.clone(), view: (*view)?, width: x.width() })
        };
        let truth = |x: &E| -> Option<String> {
            let (text, view) = names.get(&x.key())?;
            if view.is_none() { Some(text.clone()) } else { None }
        };
        let name = format!("k!{i}");
        let (body, view, is_op): (String, Option<View>, bool) = match e.op() {
            Op::Const(c) if w == 1 => ((*c == 1).to_string(), None, false),
            Op::Const(c) => (int(signed(*c, w)), Some(View::Signed), false),
            Op::Not(a) if w == 1 => (format!("(not {})", truth(a)?), None, false),
            Op::Not(a) => {
                let a = value(a)?;
                match a.view {
                    View::Signed => (format!("(- (- 1) {})", a.text), Some(View::Signed), false),
                    View::Unsigned => (format!("(- {} {})", ones(w), a.text), Some(View::Unsigned), false),
                }
            }
            Op::Bin(f @ (Bin::And | Bin::Or | Bin::Xor), a, b) if w == 1 => {
                let f = match f {
                    Bin::And => "and",
                    Bin::Or => "or",
                    _ => "xor",
                };
                (format!("({f} {} {})", truth(a)?, truth(b)?), None, false)
            }
            Op::Bin(Bin::Eq, a, b) if a.width() == 1 => (format!("(= {} {})", truth(a)?, truth(b)?), None, false),
            Op::Bin(Bin::Eq, a, b) => {
                let (a, b) = (value(a)?, value(b)?);
                let text = if a.view == b.view {
                    format!("(= {} {})", a.text, b.text)
                } else {
                    format!("(= {} {})", a.unsigned(), b.unsigned())
                };
                (text, None, false)
            }
            Op::Bin(Bin::Ult, a, b) if a.width() > 1 => (format!("(< {} {})", value(a)?.unsigned(), value(b)?.unsigned()), None, false),
            Op::Bin(Bin::Slt, a, b) if a.width() > 1 => (format!("(< {} {})", value(a)?.signed(), value(b)?.signed()), None, false),
            Op::Bin(f @ (Bin::Add | Bin::Sub), a, b) if w > 1 => {
                let (a, b) = (value(a)?, value(b)?);
                let view = match (f, a.view, b.view) {
                    (Bin::Add, View::Unsigned, _) | (Bin::Add, _, View::Unsigned) => View::Unsigned,
                    (Bin::Sub, View::Unsigned, View::Signed) => View::Unsigned,
                    _ => View::Signed,
                };
                let f = if *f == Bin::Add { "+" } else { "-" };
                (format!("({f} {} {})", a.text, b.text), Some(view), true)
            }
            Op::Bin(Bin::Mul, a, b) if w > 1 => {
                let (c, x) = match (a.as_const(), b.as_const()) {
                    (Some(c), _) => (c, b),
                    (_, Some(c)) => (c, a),
                    _ => return None,
                };
                let x = value(x)?;
                (format!("(* {} {})", int(signed(c, w)), x.text), Some(x.view), true)
            }
            Op::Bin(Bin::Shl, a, b) if w > 1 => {
                let k = b.as_const().filter(|k| *k < w as u128)? as u32;
                let a = value(a)?;
                (format!("(* {} {})", pow2(k), a.text), Some(a.view), true)
            }
            Op::Bin(Bin::Lshr, a, b) if w > 1 => {
                let k = b.as_const()?;
                if k >= w as u128 {
                    ("0".into(), Some(View::Signed), false)
                } else {
                    (format!("(div {} {})", value(a)?.unsigned(), pow2(k as u32)), Some(View::Unsigned), false)
                }
            }
            Op::Bin(Bin::Ashr, a, b) if w > 1 => {
                let k = b.as_const()?.min(w as u128 - 1) as u32;
                (format!("(div {} {})", value(a)?.signed(), pow2(k)), Some(View::Signed), false)
            }
            Op::Bin(Bin::And, a, b) if w > 1 => {
                let (m, x) = match (a.as_const(), b.as_const()) {
                    (Some(m), _) => (m, b),
                    (_, Some(m)) => (m, a),
                    _ => return None,
                };
                // A mask of the low bits only.
                if m == 0 || m.checked_add(1).is_some_and(|n| !n.is_power_of_two()) {
                    return None;
                }
                let k = 128 - m.leading_zeros();
                (format!("(mod {} {})", value(x)?.text, pow2(k)), Some(View::Unsigned), false)
            }
            Op::Ite(c, a, b) if w == 1 => (format!("(ite {} {} {})", truth(c)?, truth(a)?, truth(b)?), None, false),
            Op::Ite(c, a, b) => {
                let (a, b) = (value(a)?, value(b)?);
                let c = truth(c)?;
                if a.view == b.view {
                    (format!("(ite {c} {} {})", a.text, b.text), Some(a.view), false)
                } else {
                    (format!("(ite {c} {} {})", a.unsigned(), b.unsigned()), Some(View::Unsigned), false)
                }
            }
            // The one bit of a truth.
            Op::Extract(_, a) if a.width() == 1 => (truth(a)?, None, false),
            Op::Extract(lo, a) if w == 1 => {
                (format!("(= (mod (div {} {}) 2) 1)", value(a)?.unsigned(), pow2(*lo)), None, false)
            }
            Op::Extract(lo, a) => {
                (format!("(mod (div {} {}) {})", value(a)?.unsigned(), pow2(*lo), pow2(w)), Some(View::Unsigned), false)
            }
            // The high bits above the low ones: exact, as both are in range.
            Op::Concat(hi, lo) if hi.width() > 1 && lo.width() > 1 => {
                let (hi, lo) = (value(hi)?.unsigned(), value(lo)?.unsigned());
                (format!("(+ (* {} {hi}) {lo})", pow2(lo_width(e))), Some(View::Unsigned), false)
            }
            Op::Zext(a) if a.width() == 1 => (format!("(ite {} 1 0)", truth(a)?), Some(View::Unsigned), false),
            Op::Zext(a) => (value(a)?.unsigned(), Some(View::Unsigned), false),
            Op::Sext(a) if a.width() == 1 => (format!("(ite {} (- 1) 0)", truth(a)?), Some(View::Signed), false),
            Op::Sext(a) => (value(a)?.signed(), Some(View::Signed), false),
            Op::App(f, a) if w > 1 && a.width() > 1 => {
                if functions.insert(f.clone()) {
                    writeln!(out, "(declare-fun {f} (Int) Int)").unwrap();
                }
                (format!("({f} {})", value(a)?.unsigned()), Some(View::Unsigned), false)
            }
            other => {
                if std::env::var_os("RUSTLE_INTS_TRACE").is_some() {
                    let what = format!("{other:?}");
                    let short: String = what.chars().take_while(|c| *c != ',' && *c != ' ').collect();
                    eprintln!("ints: not translated: {short} of {w} bits");
                }
                return None;
            }
        };
        let sort = if view.is_some() { "Int" } else { "Bool" };
        if is_op {
            // A switch that makes it wrap, which makes it exact whatever its operands.
            let r = ranges.len();
            let wrapped = match view.unwrap() {
                View::Unsigned => format!("(mod {name}r {})", pow2(w)),
                View::Signed => format!("(- (mod (+ {name}r {h}) {m}) {h})", h = pow2(w - 1), m = pow2(w)),
            };
            writeln!(out, "(define-fun {name}r () Int {body})\n(declare-const w!{r} Bool)").unwrap();
            writeln!(out, "(define-fun {name} () Int (ite w!{r} {wrapped} {name}r))").unwrap();
        } else {
            writeln!(out, "(define-fun {name} () {sort} {body})").unwrap();
        }
        if let Op::App(..) = e.op() {
            // What a function gives is the unsigned value of its bits.
            let range = Value { text: name.clone(), view: View::Unsigned, width: w }.range();
            writeln!(out, "(assert {range})").unwrap();
        }
        if is_op {
            below.insert(ranges.len());
            let range = Value { text: name.clone(), view: view.unwrap(), width: w }.range();
            ranges.push((range, below.iter().copied().collect()));
        }
        names.insert(e.key(), (name, view));
        under.insert(e.key(), Rc::new(below));
    }
    let mut parts = vec![];
    let mut found = vec![];
    conjuncts(question, false, &mut found);
    for (e, negated) in found {
        let (text, view) = names.get(&e.key())?;
        if view.is_some() {
            return None;
        }
        let text = if negated { format!("(not {text})") } else { text.clone() };
        parts.push((text, under[&e.key()].iter().copied().collect()));
    }
    Some(Ints { base: out, parts, ranges })
}
