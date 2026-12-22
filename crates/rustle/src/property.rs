//! Proofs that something holds for every position in a slice, such as that it is sorted, for
//! code with any loops, also nested ones.
//!
//! Paths are cut where a loop starts again, as in `loops`. The invariant of each such place
//! has variables of its own, such as how far the loop is. It says what registers and the
//! stack hold in terms of them, and gives facts. Those may be about every `p` and `q`. With
//! them come measures. For every path, Z3 has to prove that
//!
//! 1. if it ends at a place with an invariant, there are values of that one's variables for
//!    which it holds. This says which: anything that works will do.
//! 2. on the way there, the first measure that changes gets smaller. As these are numbers
//!    from 0 up, no loop can go on forever.
//! 3. if it returns, the spec holds.
//!
//! Z3 is never asked about "every `p`". To prove such a fact, `p` is a variable about which
//! nothing is known. To use one, it is written out for the few positions that matter, which
//! can only make a proof fail.
//!
//! That elements only change places is proved by counting: for a value `x` about which nothing
//! is known, writes to the slice have to add as many `x` as they overwrite.
//!
//! `guess` finds invariants. It is not trusted. Everything in this file is.

use crate::arch::State;
use crate::arch::memory::Lent;
use crate::exec::{End, Halt, Loops, Path};
use crate::expr::{Bin, E, Env};
use crate::guess;
use crate::loops::{Loc, read, set};
use crate::solver::{self, Answer, Given, prove_goals};
use crate::specs::{self, Call, Property};
use crate::verify::{Problem, SECONDS};
use std::collections::BTreeSet;
use std::rc::Rc;

/// The bits of a position that make a difference to its address, for elements of 4 bytes.
/// Two positions that are the same in these are the same element.
const POSITION: u32 = 62;
const SHIFT: u32 = 2;
const BYTES: u32 = 1 << SHIFT;
const WIDTH: u32 = BYTES * 8;

/// What each position in the slice holds, given 64 bits of which the lowest `POSITION` count.
pub type Elements = Rc<dyn Fn(&E) -> E>;

/// A sum of positions: some variables, each added or subtracted, the length and a constant.
#[derive(Clone, PartialEq, Eq, Default)]
pub struct Term {
    /// Which variables, and whether they are subtracted.
    pub vars: Vec<(usize, bool)>,
    /// How often the length is added.
    pub len: i64,
    pub plus: i64,
}

impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for (v, negative) in &self.vars {
            write!(f, "{}t{v}", if *negative { "-" } else { "+" })?;
        }
        match self.len {
            0 => {}
            1 => write!(f, "+len")?,
            n => write!(f, "{n:+}*len")?,
        }
        write!(f, "{:+}", self.plus)
    }
}

/// A value of an element's size.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Var(usize),
    Argument(usize),
    /// What this position holds.
    At(Term),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    Less,
    NotGreater,
    Greater,
    NotLess,
}

/// Something that an invariant says. Positions are compared as signed numbers, since a loop
/// that counts down may end at -1.
#[derive(Clone, Debug)]
pub enum Fact {
    /// The first is at most the second.
    AtMost(Term, Term),
    /// The first is less than the second.
    Less(Term, Term),
    /// The two differ by a multiple of 2.
    SameParity(Term, Term),
    /// The first is where the first child of the second is in a heap: twice it, plus 1.
    Child(Term, Term),
    /// Every element from `from` to before `to` is in this order to `value`, if `positive`
    /// is above 0.
    Range { from: Term, to: Term, positive: Option<Term>, order: Order, value: Value },
    /// Every two elements from `from` to before `to` are in order, unless one is at
    /// `except.0` or the later one is at `except.1`. If `across`, then only if that is
    /// after the first and not after the second.
    Sorted { from: Term, to: Term, except: (Option<Term>, Option<Term>), across: Option<Term> },
    /// Each value occurs as often as at the start. If a position and a value are given, they do
    /// once that position holds that value.
    Counts(Option<(Term, Value)>),
    /// A heap before `to`: each element is at most its parent, at (p - 1) / 2, if that is at
    /// `from` or later. The children of `hole` need not be, but if it has such a parent, they
    /// are at most that one.
    Heap { from: Term, to: Term, hole: Option<Term> },
}

/// Where the parent of `p` is in a heap, for `p` from 1 on.
fn parent(p: &E) -> E {
    p.sub(&E::konst(1, 64)).shift(Bin::Ashr, 1)
}

/// That the first element of a heap is the largest, at `p`, if the heap starts at 0. Since it
/// ends in the slice, it is shorter than `top_is_proven` needs.
fn top_of(fact: &Fact, view: &View, p: &E) -> Option<E> {
    let Fact::Heap { from, to, hole: None } = fact else { return None };
    let to = to.value(view);
    let is_in = from.value(view).is_zero().and(&at_most(&E::konst(0, 64), p)).and(&p.slt(&to));
    let is_in = is_in.and(&at_most(&to, &view.call.len(0)));
    let first = (view.at)(&E::konst(0, 64));
    Some(is_in.implies(&first.ult(&(view.at)(p)).not()))
}

/// Whether Z3 proves the step of the induction behind `top_of`, which is on `p`: if each
/// element is at most its parent, and the parent is at most the first, so is the element.
/// The parent comes before it, so this covers every position.
fn top_is_proven() -> bool {
    static PROVEN: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PROVEN.get_or_init(|| {
        let at = |p: &E| E::app("top_at", &p.low(POSITION), WIDTH);
        let (p, len) = (E::var("top_p", 64), E::var("top_len", 64));
        let (zero, up) = (E::konst(0, 64), parent(&p));
        let at_most_of = |a: &E, b: &E| at(b).ult(&at(a)).not();
        let given = at_most(&E::konst(1, 64), &p)
            .and(&p.slt(&len))
            .and(&len.slt(&E::konst(1 << POSITION, 64)))
            .and(&at_most_of(&p, &up))
            .and(&at_most_of(&up, &zero));
        let step = at_most(&zero, &up).and(&up.slt(&p)).and(&at_most_of(&p, &zero));
        matches!(solver::prove(&given.implies(&step), SECONDS), Ok(Answer::Proven))
    })
}

/// A variable, and where to read it off on arrival.
#[derive(Clone, Debug)]
pub struct Var {
    pub loc: Loc,
    pub kind: Kind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The low bits are an element's value.
    Value,
    Position(Scale),
}

/// How a position is stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scale {
    Plain,
    Bytes,
    Address,
}

/// What a register or stack slot holds.
#[derive(Clone, Debug)]
pub enum Shape {
    /// This, which depends only on the function's start.
    Same(E),
    Position(Scale, Term),
    /// An element's value. Any bits above it are zero, or if `garbage`, anything.
    Value { value: Value, garbage: bool },
}

/// A place where paths are cut, with its invariant.
pub struct Head {
    pub pc: u64,
    pub vars: Vec<Var>,
    /// Positions that depend only on the arguments. As variables, they come after `vars`.
    pub fixed: Vec<E>,
    pub shapes: Vec<(Loc, Shape)>,
    pub facts: Vec<Fact>,
    /// The same number of them at each head.
    pub measures: Vec<Term>,
}

/// What facts are about, at one moment.
struct View<'a> {
    call: &'a Call,
    vars: Vec<E>,
    at: Elements,
    /// How much more often `x` occurs than at the start.
    extra: E,
}

/// Any value of an element.
fn some_value() -> E {
    E::var("x", WIDTH)
}

impl Term {
    fn value(&self, view: &View) -> E {
        let len = view.call.len(0);
        let mut sum = E::konst(0, 64);
        for (v, negative) in &self.vars {
            sum = if *negative { sum.sub(&view.vars[*v]) } else { sum.add(&view.vars[*v]) };
        }
        for _ in 0..self.len.abs() {
            sum = if self.len < 0 { sum.sub(&len) } else { sum.add(&len) };
        }
        sum.add(&E::konst(self.plus as u128, 64)).tidy_sum()
    }
}

impl Value {
    fn value(&self, view: &View) -> E {
        match self {
            Value::Var(v) => view.vars[*v].clone(),
            Value::Argument(i) => view.call[*i].clone(),
            Value::At(t) => (view.at)(&t.value(view)),
        }
    }
}

fn at_most(a: &E, b: &E) -> E {
    b.slt(a).not()
}

fn count(is: E) -> E {
    is.zext(64)
}

impl Fact {
    /// What this says about `p` and `q`, which matter only if it is about every one.
    fn holds(&self, view: &View, p: &E, q: &E) -> E {
        let value = |t: &Term| t.value(view);
        let any = E::bool(true);
        match self {
            Fact::AtMost(a, b) => at_most(&value(a), &value(b)),
            Fact::Less(a, b) => value(a).slt(&value(b)),
            Fact::SameParity(a, b) => value(a).sub(&value(b)).tidy_sum().bit(0).not(),
            Fact::Child(a, b) => value(a).eq(&value(b).add(&value(b)).add(&E::konst(1, 64))),
            Fact::Range { from, to, positive, order, value: other } => {
                let (it, other) = ((view.at)(p), other.value(view));
                let right = match order {
                    Order::Less => it.ult(&other),
                    Order::NotGreater => other.ult(&it).not(),
                    Order::Greater => other.ult(&it),
                    Order::NotLess => it.ult(&other).not(),
                };
                let positive = positive.as_ref().map_or(any, |t| E::konst(0, 64).slt(&value(t)));
                at_most(&value(from), p).and(&p.slt(&value(to))).and(&positive).implies(&right)
            }
            Fact::Sorted { from, to, except, across } => {
                let mut given = at_most(&value(from), p).and(&p.slt(q)).and(&q.slt(&value(to)));
                if let Some(t) = &except.0 {
                    given = given.and(&p.eq(&value(t)).not()).and(&q.eq(&value(t)).not());
                }
                if let Some(t) = &except.1 {
                    given = given.and(&q.eq(&value(t)).not());
                }
                if let Some(t) = across {
                    given = given.and(&p.slt(&value(t))).and(&at_most(&value(t), q));
                }
                given.implies(&(view.at)(q).ult(&(view.at)(p)).not())
            }
            Fact::Counts(None) => view.extra.is_zero(),
            Fact::Counts(Some((t, new))) => {
                let (x, old) = (some_value(), (view.at)(&value(t)));
                let after = view.extra.sub(&count(old.eq(&x))).add(&count(new.value(view).eq(&x)));
                after.is_zero()
            }
            Fact::Heap { from, to, hole } => {
                let (up, from) = (parent(p), value(from));
                let is_in = at_most(&E::konst(1, 64), p).and(&p.slt(&value(to))).and(&at_most(&from, &up));
                let under = |above: &E| (view.at)(above).ult(&(view.at)(p)).not();
                let Some(hole) = hole else { return is_in.implies(&under(&up)) };
                let hole = value(hole);
                let above_hole = parent(&hole);
                let has_parent = at_most(&E::konst(1, 64), &hole).and(&at_most(&from, &above_hole));
                let elsewhere = up.eq(&hole).not().implies(&under(&up));
                let at_hole = up.eq(&hole).and(&has_parent).implies(&under(&above_hole));
                is_in.implies(&elsewhere.and(&at_hole))
            }
        }
    }
    /// Whether it is about every `p`, and every `q`.
    fn is_about(&self) -> (bool, bool) {
        (matches!(self, Fact::Range { .. } | Fact::Sorted { .. } | Fact::Heap { .. }), matches!(self, Fact::Sorted { .. }))
    }
}

impl Var {
    /// The variable's value for `state`. Nothing depends on this being a good choice.
    fn choose(&self, call: &Call, state: &State) -> Option<E> {
        let stored = read(state, self.loc)?;
        Some(match self.kind {
            Kind::Value => stored.low(WIDTH),
            Kind::Position(Scale::Plain) => stored.tidy_sum(),
            Kind::Position(scale) => {
                let distance = if scale == Scale::Address { stored.sub(&call[0]) } else { stored };
                match distance.unshift(SHIFT) {
                    Some((position, _)) => position,
                    None => distance.shift(Bin::Ashr, SHIFT),
                }
            }
        })
    }
    fn width(&self) -> u32 {
        if self.kind == Kind::Value { WIDTH } else { 64 }
    }
}

impl Shape {
    /// What `loc` holds. `garbage` names bits that can be anything.
    fn value(&self, view: &View, loc: Loc, garbage: &str) -> E {
        match self {
            Shape::Same(e) => e.clone(),
            Shape::Position(Scale::Plain, t) => t.value(view),
            Shape::Position(Scale::Bytes, t) => t.value(view).shift(Bin::Shl, SHIFT),
            Shape::Position(Scale::Address, t) => view.call[0].add(&t.value(view).shift(Bin::Shl, SHIFT)),
            Shape::Value { value, garbage: false } => value.value(view).zext(loc.width()),
            Shape::Value { value, .. } => {
                E::var(garbage, loc.width() - WIDTH).concat(&value.value(view))
            }
        }
    }
    /// Whether that is what is `found` there, for some garbage.
    fn holds(&self, view: &View, loc: Loc, found: &E) -> E {
        match self {
            Shape::Value { value, garbage: true } => found.low(WIDTH).equals(&value.value(view)),
            _ => found.equals(&self.value(view, loc, "")),
        }
    }
}

/// The position of an address in the slice, and which byte of the element it is.
fn position(call: &Call, address: &E) -> (E, E) {
    let distance = address.sub(&call[0]);
    match distance.unshift(SHIFT) {
        Some((position, byte)) => (position, E::konst(byte as u128, SHIFT)),
        None => (distance.shift(Bin::Lshr, SHIFT), distance.low(SHIFT)),
    }
}

/// The positions that a path reads and writes, which are those that matter to it.
fn touched(call: &Call, lent: &Lent) -> Vec<E> {
    let mut all: Vec<E> = vec![];
    let reads = lent.reads.iter().map(|(at, size)| (at, *size));
    for (at, size) in reads.chain(lent.writes().iter().map(|(at, v)| (at, v.width() / 8))) {
        for i in 0..size.div_ceil(BYTES) {
            let p = position(call, at).0.add(&E::konst(i as u128, 64));
            if !all.iter().any(|other| other.same(&p)) {
                all.push(p);
            }
        }
    }
    all
}

/// What the writes of a path do to the elements that were there before.
struct Change {
    after: Elements,
    /// How many more `x` there are.
    extra: E,
    /// Whether each write is of whole elements. Unless this is proved, the rest means nothing.
    /// That they are inside of the slice is an obligation of the path itself.
    whole: Vec<E>,
}

fn change(call: &Call, before: &Elements, lent: &Lent) -> Result<Change, String> {
    let mut after = before.clone();
    let (mut extra, mut whole) = (E::konst(0, 64), vec![]);
    for (at, value) in lent.writes() {
        if value.width() % WIDTH != 0 {
            return Err("it writes a part of an element".into());
        }
        let (first, byte) = position(call, at);
        whole.push(byte.is_zero());
        for i in 0..value.width() / WIDTH {
            let to = first.add(&E::konst(i as u128, 64));
            let (new, old) = (value.bits(i * WIDTH, WIDTH), after(&to));
            let is_x = |v: &E| count(v.eq(&some_value()));
            extra = extra.sub(&is_x(&old)).add(&is_x(&new));
            let earlier = after.clone();
            after = Rc::new(move |p| p.low(POSITION).eq(&to.low(POSITION)).ite(&new, &earlier(p)));
        }
    }
    Ok(Change { after, extra, whole })
}

/// Where a path starts: the function's start, or a head in any state that its invariant allows.
struct Start<'a> {
    pc: u64,
    state: State,
    view: View<'a>,
    head: Option<&'a Head>,
}

fn property<'a>(p: &Problem<'a>) -> Result<&'static Property, String> {
    let property = p.spec.property.as_ref().ok_or("the spec has no property")?;
    let one = p.call.pointers().count() == 1 && p.call.pointers().all(|(i, param)| i == 0 && param.bytes() == BYTES);
    if one { Ok(property) } else { Err("the function has to take one slice of 32-bit integers, first".into()) }
}

fn original(call: &Call) -> Elements {
    let call = call.clone();
    Rc::new(move |p| call.at(0, p))
}

fn start<'a>(p: &'a Problem, head: Option<&'a Head>) -> Start<'a> {
    let call = &p.call;
    let Some(head) = head else {
        let view = View { call, vars: vec![], at: original(call), extra: E::konst(0, 64) };
        return Start { pc: 0, state: p.entry.clone(), view, head: None };
    };
    let prefix = format!("h{:x}", head.pc);
    let vars = head.vars.iter().enumerate().map(|(i, v)| E::var(format!("{prefix}_t{i}"), v.width()));
    let mut state = p.entry.forgotten(&prefix);
    let mut view = View {
        call,
        vars: vars.chain(head.fixed.iter().cloned()).collect(),
        at: original(call),
        extra: E::konst(0, 64),
    };
    if p.writes_memory() {
        // The slice holds anything, apart from what the facts say.
        let (name, call) = (format!("{prefix}_at"), call.clone());
        let at: Elements = Rc::new(move |p| E::app(&name, &p.low(POSITION), WIDTH));
        view.at = at.clone();
        view.extra = E::var(format!("{prefix}_extra"), 64);
        state.lent.start = Some(Rc::new(move |address| {
            let (p, byte) = position(&call, address);
            let element = at(&p);
            let part = |i: u32| element.bits(i * 8, 8);
            let is = |i: u32| byte.eq(&E::konst(i as u128, SHIFT));
            (1..BYTES).fold(part(0), |other, i| is(i).ite(&part(i), &other))
        }));
    }
    for (i, (loc, shape)) in head.shapes.iter().enumerate() {
        set(&mut state, *loc, &shape.value(&view, *loc, &format!("{prefix}_garbage{i}")));
    }
    Start { pc: head.pc, state, view, head: Some(head) }
}

/// Something that has to be true at the end of a path, for every `p`, `q` and `x`.
pub struct Goal {
    pub about: About,
    pub holds: E,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum About {
    /// The head with this number, and which of its shapes or facts.
    Shape(usize, usize),
    Fact(usize, usize),
    /// That the measures get smaller.
    Measures,
    Other,
}

/// What a path has to prove, and what it may use.
struct Task {
    given: Given,
    goals: Vec<Goal>,
}

fn sorted_at_start(call: &Call, p: &E, q: &E) -> E {
    let in_order = call.at(0, q).ult(&call.at(0, p)).not();
    p.ult(q).and(&q.ult(&call.len(0))).implies(&in_order)
}

fn task(p: &Problem, from: &Start, path: &Path, heads: &[Head], measured: bool) -> Result<Task, String> {
    let property = property(p)?;
    let call = &p.call;
    let (any_p, any_q) = (E::var("p", 64), E::var("q", 64));
    let change = change(call, &from.view.at, &path.state.lent)?;
    let extra = from.view.extra.add(&change.extra);

    let mut goals: Vec<Goal> = vec![];
    let mut other = |holds: E| goals.push(Goal { about: About::Other, holds });
    change.whole.iter().for_each(|w| other(w.clone()));
    let mut positions = vec![any_p.clone(), any_q.clone()];
    match call.len(0).as_const() {
        // With a known length, these are all that there are.
        Some(len) => positions.extend((0..len).map(|i| E::konst(i, 64))),
        None => positions.extend(touched(call, &path.state.lent)),
    }
    match &path.end {
        End::Cut(pc) => {
            let to = heads.iter().position(|h| h.pc == *pc).ok_or("a path ends at an unknown place")?;
            let head = &heads[to];
            let mut vars = vec![];
            for v in &head.vars {
                let gone = || format!("a variable of the loop at {} is gone: {v:?}", p.describe(head.pc));
                vars.push(v.choose(call, &path.state).ok_or_else(gone)?);
            }
            vars.extend(head.fixed.iter().cloned());
            let view = View { call, vars, at: change.after, extra };
            for (i, (loc, shape)) in head.shapes.iter().enumerate() {
                let holds = read(&path.state, *loc).map_or(E::bool(false), |v| shape.holds(&view, *loc, &v));
                goals.push(Goal { about: About::Shape(to, i), holds });
            }
            for (i, fact) in head.facts.iter().enumerate() {
                goals.push(Goal { about: About::Fact(to, i), holds: fact.holds(&view, &any_p, &any_q) });
            }
            if let (Some(before), true) = (from.head, measured) {
                if before.measures.len() != head.measures.len() {
                    return Err("the loops have different measures".into());
                }
                let pairs = before.measures.iter().zip(&head.measures).rev();
                let smaller = pairs.fold(E::bool(false), |later, (old, new)| {
                    let (old, new) = (old.value(&from.view), new.value(&view));
                    new.ult(&old).or(&new.eq(&old).and(&later))
                });
                goals.push(Goal { about: About::Measures, holds: smaller });
            }
        }
        End::Return { .. } => {
            other(p.behaves(path));
            let result = p.result(&path.state);
            if p.spec.ret == 64 {
                positions.push(result.clone());
            }
            let end = specs::End { result, at: &*change.after };
            other((property.holds)(call, &end, &any_p, &any_q));
            if property.permutes {
                other(extra.is_zero());
            }
        }
        End::Fault(_) | End::Unsupported(_) => other(E::bool(false)),
    }

    let (mut always, mut others) = (path.cond.and(&p.guarantees(std::slice::from_ref(path))), vec![]);
    for fact in from.head.iter().flat_map(|h| &h.facts) {
        let one = &positions[..1];
        let (every_p, every_q) = fact.is_about();
        for p in if every_p { &positions } else { one } {
            for q in if every_q { &positions } else { one } {
                let holds = fact.holds(&from.view, p, q);
                if every_p { others.push(holds) } else { always = always.and(&holds) }
            }
        }
        if matches!(fact, Fact::Heap { hole: None, .. }) && top_is_proven() {
            others.extend(positions.iter().filter_map(|p| top_of(fact, &from.view, p)));
        }
    }
    if property.needs_sorted {
        for p in &positions {
            for q in &positions {
                others.push(sorted_at_start(call, p, q));
            }
        }
    }
    Ok(Task { given: Given { always, others }, goals })
}

/// The paths from the function's start, or from a head, to where they are cut.
/// The state that the paths from `head` start in.
pub fn start_state(p: &Problem, head: &Head) -> crate::arch::State {
    start(p, Some(head)).state
}

pub fn paths_from(p: &Problem, head: Option<&Head>, cuts: &BTreeSet<u64>) -> Result<Vec<Path>, Halt> {
    let from = start(p, head);
    p.run((from.pc, from.state), Loops::Cut(cuts))
}

/// Which goals of these paths are wrong for the inputs that Z3 finds, if any. This only helps
/// to improve a guess.
pub fn wrong(p: &Problem, from: Option<&Head>, paths: &[Path], heads: &[Head], seconds: u32) -> Result<Vec<About>, String> {
    let from = start(p, from);
    let mut all = vec![];
    for path in paths.iter().filter(|path| matches!(path.end, End::Cut(_))) {
        let Task { given, goals } = task(p, &from, path, heads, false)?;
        let goals: Vec<Goal> = goals.into_iter().filter(|g| !all.contains(&g.about)).collect();
        let holds: Vec<E> = goals.iter().map(|g| g.holds.clone()).collect();
        for (goal, answer) in goals.iter().zip(prove_goals(&given, &holds, seconds, false)) {
            match answer {
                Ok(Answer::Proven) => {}
                Ok(Answer::Refuted(_)) if goal.about == About::Other => return Err("a write is not of whole elements".into()),
                // Without a proof, a guess is of no use.
                Ok(Answer::Refuted(_)) | Err(_) => all.push(goal.about),
            }
        }
    }
    Ok(all)
}

/// Proves that a function with loops has the property. An error is why there is no proof,
/// which doesn't mean that the function is wrong.
pub fn prove(p: &Problem, at: u64) -> Result<(), String> {
    property(p)?;
    let (heads, cuts) = guess::invariants(p, at)?;
    check(p, &heads, &cuts)
}

/// Whether an expression means the same during the whole call. The variables of heads don't.
pub fn is_fixed(e: &E) -> bool {
    !e.mentions(|name| name.starts_with('h') || matches!(name, "p" | "q" | "x"))
}

/// The proof itself: every path, from the start and from each head, does what it has to.
fn check(p: &Problem, heads: &[Head], cuts: &BTreeSet<u64>) -> Result<(), String> {
    for head in heads {
        let same = head.shapes.iter().filter_map(|(_, s)| if let Shape::Same(e) = s { Some(e) } else { None });
        if !same.chain(&head.fixed).all(is_fixed) {
            return Err("an invariant is about something that changes, which is a bug in Rustle".into());
        }
    }
    for head in std::iter::once(None).chain(heads.iter().map(Some)) {
        let from = start(p, head);
        let place = head.map_or("its start".into(), |h| format!("the loop at {}", p.describe(h.pc)));
        for path in paths_from(p, head, cuts).map_err(|_| format!("found a new loop from {place} on"))? {
            let Task { given, goals } = task(p, &from, &path, heads, true)?;
            let holds: Vec<E> = goals.iter().map(|g| g.holds.clone()).collect();
            for (goal, answer) in goals.iter().zip(prove_goals(&given, &holds, SECONDS, true)) {
                if std::env::var_os("RUSTLE_TRACE").is_some() && !matches!(answer, Ok(Answer::Proven)) {
                    let to = match &path.end {
                        End::Cut(pc) => p.describe(*pc),
                        End::Return { .. } => "the return".into(),
                        _ => "a fault".into(),
                    };
                    let what = if answer.is_ok() { "refuted" } else { "undecided" };
                    eprintln!("proof: from {place} to {to}, {what}: {:?}", goal.about);
                }
                if let Answer::Refuted(_) = answer? {
                    return Err(match path.end {
                        End::Unsupported(why) => why,
                        _ => format!("found no proof that it is right from {place} on"),
                    });
                }
            }
        }
    }
    Ok(())
}

/// What makes a path right that starts where the function does. If the length is known, this
/// is exact. If not, it may be too strict.
pub fn rights(p: &Problem, path: &Path) -> Vec<E> {
    match task(p, &start(p, None), path, &[], false) {
        Ok(Task { given, goals }) => {
            let given = given.others.iter().fold(given.always.clone(), |all, other| all.and(other));
            goals.iter().map(|g| given.implies(&g.holds)).collect()
        }
        Err(_) => vec![E::bool(false)],
    }
}

/// Says what this path leaves that the spec doesn't allow, on an input that takes it.
pub fn explain(p: &Problem, path: &Path, env: &Env) -> Option<String> {
    let property = property(p).ok()?;
    let change = change(&p.call, &original(&p.call), &path.state.lent).ok()?;
    let get = |e: &E| e.eval(env);
    let (a, b) = (E::var("p", 64), E::var("q", 64));
    let end = specs::End { result: p.result(&path.state), at: &*change.after };
    if get(&(property.holds)(&p.call, &end, &a, &b)) == Some(0) {
        if p.spec.ret != 0 {
            return Some(format!("returns {:#x}, which is not right", get(&end.result)?));
        }
        let (x, y) = (get(&(change.after)(&a))?, get(&(change.after)(&b))?);
        return Some(format!("leaves {x:#x} at {} and {y:#x} at {}", get(&a)?, get(&b)?));
    }
    if property.permutes && get(&change.extra.is_zero()) == Some(0) {
        return Some(format!("changes how often {:#x} occurs", get(&some_value())?));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_parent_is_half_way_back() {
        for (child, up) in [(1, 0), (2, 0), (3, 1), (4, 1), (5, 2), (6, 2), (100, 49)] {
            assert_eq!(parent(&E::konst(child, 64)).as_const(), Some(up), "the parent of {child}");
        }
    }

    #[test]
    fn the_first_of_a_heap_is_its_largest() {
        assert!(top_is_proven(), "Z3 does not prove the step of the induction behind top_of");
    }
}
