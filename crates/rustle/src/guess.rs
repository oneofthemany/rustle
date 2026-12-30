//! Guesses invariants for `property`, from what happens on sample inputs. Nothing here is
//! trusted: with a bad guess there is no proof.

use crate::arch::State;
use crate::cases::Case;
use crate::exec::{End, Halt, Loops, Path};
use crate::expr::E;
use crate::loops::{Loc, random, read};
use crate::property::{About, Fact, Head, Kind, Order, Scale, Shape, Term, Value, Var, is_fixed, paths_from, start_state, wrong};
use crate::specs::Param;
use crate::verify::Problem;
use std::collections::{BTreeMap, BTreeSet};

/// How long Z3 may take to decide about one guess. A few of those that matter take some
/// seconds, and more on a computer that is slow or busy.
const SECONDS: u32 = 60;
/// How far apart two positions may be to be written as one variable. Unrolled loops need more
/// than 1.
const FARTHEST: i64 = 8;
/// How often guesses may be changed.
const ROUNDS: usize = 60;

/// An arrival at a head in a sample, in plain numbers.
struct Arrival {
    state: State,
    len: i64,
    start: u64,
    args: Vec<u32>,
    elements: Vec<u32>,
    original: Vec<u32>,
    /// The values of the head's variables.
    vars: Vec<i64>,
}

struct Sample {
    env: std::rc::Rc<crate::expr::Env>,
    arrivals: Vec<(u64, State)>,
    start: u64,
    args: Vec<u32>,
    original: Vec<u32>,
}

/// Samples, and the loops of the function's own code that they go through. A loop whose every
/// turn goes through a loop that it calls would otherwise have no head of its own.
fn samples(p: &Problem, cuts: &BTreeSet<u64>) -> Result<(Vec<Sample>, BTreeSet<u64>), String> {
    let mut own = BTreeSet::new();
    let mut seed = 1;
    let lens: Vec<u64> = if p.writes_memory() {
        vec![7, 1, 2, 3, 4, 5, 6, 7, 8, 5, 6, 7, 4, 8, 6, 7, 5, 8, 4, 7, 6, 8, 5, 7, 6, 8, 7, 8]
    } else {
        (0..3).flat_map(|_| [9, 1, 2, 3, 4, 5, 7, 8, 13, 16, 28, 37, 6, 23]).collect()
    };
    let mut all = vec![];
    for (n, len) in lens.into_iter().enumerate() {
        let mut state = seed;
        let mut at = 0;
        // In some samples, many elements are the same, or each is less than the one before it.
        // These rule out most guesses about order that only seem right.
        let mut bytes = || {
            at += 1;
            let r = random(&mut state) >> 9;
            let small = match n % 6 {
                2 => r % 5,
                3 if p.writes_memory() => r % 2,
                4 if p.writes_memory() => 250u64.saturating_sub(at / (4 << (n / 6 % 3))),
                5 => r % 3,
                _ => return r,
            };
            if at % 4 == 1 { small } else { 0 }
        };
        let mut numbers = seed ^ 1 << 40;
        let mut place = |i: usize, _| ((i as u64 + 1) << 33) + n as u64 * 4096;
        let case = Case::new(p.spec, len, n % 2 == 1, &mut bytes, &mut || random(&mut numbers), &mut place);
        seed = state ^ numbers;
        let mut known = p.assign(&case.env);
        known.entry.sample = Some(std::rc::Rc::new(known.entry.with_some_stack(&case.env)));
        let (mut arrivals, mut first, mut last) = (vec![], true, None);
        let mut observe = |pc: u64, state: &State| {
            if cuts.contains(&pc) && !std::mem::take(&mut first) {
                arrivals.push((pc, state.clone()));
            }
            first = false;
            // A jump back in the function's own code, which is the first instance.
            if pc >> 32 == 0 {
                if last.is_some_and(|l| pc <= l) {
                    own.insert(pc);
                }
                last = Some(pc);
            }
        };
        match known.run((0, known.entry.clone()), Loops::Known(&mut observe)) {
            Err(Halt::Garbage) => return Err("a loop depends on garbage".into()),
            Err(_) => return Err("a loop does not seem to end".into()),
            Ok(_) => {}
        }
        let number = |b: &[u8]| u32::from_le_bytes(b.try_into().expect("elements have 4 bytes"));
        let (_, start, contents) = &case.memory[0];
        let args = known.call.params().map(|(i, param)| match param {
            Param::Int(_) => known.call[i].as_const().unwrap() as u32,
            _ => 0,
        });
        all.push(Sample {
            args: args.collect(),
            start: *start,
            original: contents.chunks(4).map(number).collect(),
            env: case.env.clone(),
            arrivals,
        });
    }
    Ok((all, own))
}

impl Term {
    fn plus(plus: i64) -> Term {
        Term { plus, ..Term::default() }
    }
    fn var(v: usize) -> Term {
        Term { vars: vec![(v, false)], ..Term::default() }
    }
    fn len() -> Term {
        Term { len: 1, ..Term::default() }
    }
    fn and(&self, plus: i64) -> Term {
        Term { plus: self.plus + plus, ..self.clone() }
    }
    fn negated(&self) -> Term {
        Term { vars: self.vars.iter().map(|(v, n)| (*v, !n)).collect(), len: -self.len, plus: -self.plus }
    }
    fn added(&self, other: &Term) -> Term {
        let vars = self.vars.iter().chain(&other.vars).copied().collect();
        Term { vars, len: self.len + other.len, plus: self.plus + other.plus }
    }
    fn number(&self, a: &Arrival) -> i64 {
        let vars: i64 = self.vars.iter().map(|(v, negative)| if *negative { -a.vars[*v] } else { a.vars[*v] }).sum();
        vars + self.len * a.len + self.plus
    }
}

impl Value {
    fn number(&self, a: &Arrival) -> Option<u32> {
        match self {
            Value::Var(v) => Some(a.vars[*v] as u32),
            Value::Argument(i) => Some(a.args[*i]),
            Value::At(t) => a.elements.get(usize::try_from(t.number(a)).ok()?).copied(),
        }
    }
}

impl Order {
    const ALL: [Order; 4] = [Order::Less, Order::NotGreater, Order::Greater, Order::NotLess];
    fn is(self, a: u32, b: u32) -> bool {
        match self {
            Order::Less => a < b,
            Order::NotGreater => a <= b,
            Order::Greater => a > b,
            Order::NotLess => a >= b,
        }
    }
}

/// A fact that held in every sample.
struct Candidate {
    fact: Fact,
    /// Which positions or pairs it is about, over all arrivals, if it is about every one, and
    /// what it says about them. It isn't needed if others say it about all of these.
    covers: Option<(Says, Vec<u64>)>,
    alive: bool,
}

#[derive(Clone, PartialEq)]
enum Says {
    InOrder,
    Compared(Order, Value),
    /// The first is at most the second, for two positions. There is only one thing to cover.
    AtMost(Term, Term),
    /// Elements are at most their parents, or the parents of a hole.
    Heap,
}

impl Says {
    fn implies(&self, other: &Says) -> bool {
        match (self, other) {
            (Says::Compared(a, v), Says::Compared(b, w)) => {
                let weaker = matches!((a, b), (Order::Less, Order::NotGreater) | (Order::Greater, Order::NotLess));
                v == w && (a == b || weaker)
            }
            _ => self == other,
        }
    }
}

/// A head, with everything that could still be tried.
struct Draft {
    head: Head,
    /// Guesses for each location, best first.
    shapes: Vec<(Loc, Vec<Shape>)>,
    candidates: Vec<Candidate>,
    arrivals: Vec<Arrival>,
    /// Which candidates are in `head.facts`.
    used: Vec<usize>,
    /// The paths from here, while the shapes stay the same.
    paths: Option<Vec<Path>>,
}

impl Draft {
    /// Puts the best of what is left into the head.
    fn choose(&mut self) {
        self.head.shapes = self.shapes.iter().filter_map(|(loc, s)| Some((*loc, s.first()?.clone()))).collect();
        let all = &self.candidates;
        let size = |i: usize| all[i].covers.as_ref().map_or(0, |(_, bits)| bits.iter().map(|w| w.count_ones()).sum());
        self.used = (0..all.len()).filter(|i| all[*i].alive).collect();
        // Those that say the least go first, and of the same, the one that says it the weakest way.
        let mut order: Vec<usize> = self.used.iter().copied().filter(|i| all[*i].covers.is_some()).collect();
        order.sort_by_key(|i| (size(*i), std::cmp::Reverse(*i)));
        let mut covered = BTreeSet::new();
        for strict in [false, true] {
            for i in &order {
                let (says, bits) = all[*i].covers.as_ref().unwrap();
                if covered.contains(i) || matches!(says, Says::Compared(Order::Less | Order::Greater, _)) != strict {
                    continue;
                }
                let mut left = bits.clone();
                for j in order.iter().filter(|j| *j != i && !covered.contains(*j)) {
                    let (other, bits) = all[*j].covers.as_ref().unwrap();
                    if other.implies(says) {
                        left.iter_mut().zip(bits).for_each(|(a, b)| *a &= !b);
                    }
                }
                if left.iter().all(|w| *w == 0) {
                    covered.insert(*i);
                }
            }
        }
        self.used.retain(|i| !covered.contains(i));
        self.head.facts = self.used.iter().map(|i| all[*i].fact.clone()).collect();
    }
}

/// Bits for things that are found one after another.
#[derive(Default)]
struct Bits {
    words: Vec<u64>,
    len: usize,
}

impl Bits {
    fn push(&mut self, bit: bool) {
        if self.len % 64 == 0 {
            self.words.push(0);
        }
        *self.words.last_mut().unwrap() |= (bit as u64) << (self.len % 64);
        self.len += 1;
    }
    fn any(&self) -> bool {
        self.words.iter().any(|w| *w != 0)
    }
}

/// The invariant of the head at `pc`, which a path reaches in state `first`.
fn draft(p: &Problem, samples: &[Sample], pc: u64, first: &State, unused: &BTreeSet<Loc>) -> Option<Draft> {
    let mut arrivals: Vec<Arrival> = vec![];
    for sample in samples {
        for (_, state) in sample.arrivals.iter().filter(|a| a.0 == pc) {
            let byte = |i: u64| {
                let at = E::konst(sample.start as u128 + i as u128, 64);
                state.lent.byte(&at).assign(&sample.env).as_const().map(|b| b as u32)
            };
            let element = |i: u64| (0..4).try_fold(0, |v, b| Some(v | byte(i * 4 + b)? << (8 * b)));
            arrivals.push(Arrival {
                state: state.clone(),
                len: sample.original.len() as i64,
                start: sample.start,
                args: sample.args.clone(),
                elements: (0..sample.original.len() as u64).map(element).collect::<Option<_>>()?,
                original: sample.original.clone(),
                vars: vec![],
            });
        }
    }
    let some = &arrivals.first()?.state;
    let mut locs: Vec<Loc> = (0..some.regs.len()).map(Loc::Reg).collect();
    locs.extend((0..some.vectors.len()).map(Loc::Vector));
    locs.extend(some.stack_values().into_iter().map(|(at, size)| Loc::Stack(at, size)));

    let envs = || samples.iter().flat_map(|s| s.arrivals.iter().filter(|a| a.0 == pc).map(|_| &s.env));
    let mut head = Head { pc, vars: vec![], fixed: vec![], shapes: vec![], facts: vec![], measures: vec![] };
    let mut shapes: Vec<(Loc, Vec<Shape>)> = vec![];
    // What still needs an explanation: numbers of 64 bits, and elements.
    let (mut numbers, mut values) = (vec![], vec![]);
    let mut fixed: Vec<(E, Vec<i64>)> = vec![];
    for loc in locs {
        // A sample can hold what an earlier call left there, which the path here did not write.
        if read(first, loc).is_none() || unused.contains(&loc) {
            continue;
        }
        let Some(found) = arrivals.iter().map(|a| read(&a.state, loc)).collect::<Option<Vec<E>>>() else { continue };
        let mut options = vec![];
        if let Some(e) = read(first, loc).filter(is_fixed)
            && envs().zip(&found).all(|(env, v)| e.assign(env).same(v))
        {
            let all: Option<Vec<i64>> = found.iter().map(|v| v.as_const().map(|v| v as i64)).collect();
            if let Some(all) = all.filter(|_| loc.width() == 64)
                && e.as_const().is_none()
                && !e.same(&p.call.len(0))
                && arrivals.iter().zip(&all).all(|(a, v)| (-2..=a.len + 2).contains(v))
                && fixed.iter().all(|(_, other)| *other != all)
                && arrivals.iter().zip(&all).any(|(a, v)| *v != a.len)
            {
                fixed.push((e.clone(), all));
            }
            options.push(Shape::Same(e));
        }
        if let Some(v) = found[0].as_const()
            && found.iter().all(|f| f.as_const() == Some(v))
        {
            options.push(Shape::Same(E::konst(v, loc.width())));
        }
        // A call keeps only the low halves of aarch64's v8 to v15, so this is what is left to
        // try when the proof refutes that the whole register is the same (decision d-cb695838).
        if loc.width() > 64
            && let Some(e) = read(first, loc).filter(is_fixed)
            && envs().zip(&found).all(|(env, v)| e.assign(env).low(64).same(&v.low(64)))
        {
            options.push(Shape::LowSame(e));
        }
        let is_settled = !options.is_empty();
        let slot = shapes.len();
        shapes.push((loc, options));
        if is_settled {
            continue;
        }
        let all: Option<Vec<i64>> = found.iter().map(|v| v.as_const().map(|v| v as i64)).collect();
        if let Some(all) = all.filter(|_| loc.width() == 64) {
            numbers.push((slot, all));
        }
        let low: Option<Vec<u32>> =
            found.iter().map(|v| (v.width() >= 32 && v.width() <= 64).then(|| v.low(32).as_const()).flatten().map(|v| v as u32)).collect();
        if let Some(low) = low {
            let garbage = loc.width() > 32 && !found.iter().all(|v| v.bits(32, loc.width() - 32).as_const() == Some(0));
            values.push((slot, low, garbage));
        }
    }

    // Positions. Those that count up from 0 make the simplest variables.
    let scaled = |scale: Scale, all: &[i64]| -> Option<Vec<i64>> {
        let positions = all.iter().zip(&arrivals).map(|(v, a)| match scale {
            Scale::Plain => Some(*v),
            _ => {
                let v = if scale == Scale::Address { v.wrapping_sub(a.start as i64) } else { *v };
                (v % 4 == 0).then_some(v / 4)
            }
        });
        positions.collect::<Option<Vec<_>>>()
    };
    let mut positions: Vec<(usize, i64, Vec<i64>)> = vec![];
    let mut variables: Vec<Vec<i64>> = vec![];
    for (scale, is_negative) in [
        (Scale::Plain, false),
        (Scale::Address, false),
        (Scale::Bytes, false),
        (Scale::Plain, true),
        (Scale::Bytes, true),
    ] {
        for (slot, all) in &numbers {
            if positions.iter().any(|(s, ..)| s == slot) {
                continue;
            }
            let Some(found) = scaled(scale, all) else { continue };
            let range = |a: &Arrival| if is_negative { -a.len - 2..=a.len + 2 } else { -1..=a.len + 1 };
            if !arrivals.iter().zip(&found).all(|(a, v)| range(a).contains(v)) {
                continue;
            }
            positions.push((*slot, 0, found.clone()));
            let mut options: Vec<Shape> =
                combinations(&variables, &arrivals, &found).into_iter().map(|t| Shape::Position(scale, t)).collect();
            if options.is_empty() {
                options.push(Shape::Position(scale, Term::var(variables.len())));
                head.vars.push(Var { loc: shapes[*slot].0, kind: Kind::Position(scale) });
                variables.push(found);
            }
            shapes[*slot].1 = options;
        }
    }
    let count = variables.len();
    for (i, a) in arrivals.iter_mut().enumerate() {
        a.vars = variables.iter().map(|v| v[i]).collect();
    }

    // Elements.
    let nearby: Vec<Term> = (0..count).flat_map(|v| [0, -1, 1].map(|c| Term::var(v).and(c))).collect();
    let mut seen: Vec<(Vec<u32>, usize)> = vec![];
    let mut known: Vec<Value> = vec![];
    for (slot, all, garbage) in values {
        if !shapes[slot].1.is_empty() {
            continue;
        }
        let mut options: Vec<Value> = (0..arrivals[0].args.len()).map(Value::Argument).collect();
        options.retain(|v| !matches!(v, Value::Argument(i) if !matches!(p.spec.params[*i], Param::Int(32))));
        options.extend(nearby.iter().cloned().map(Value::At));
        options.retain(|v| arrivals.iter().zip(&all).all(|(a, found)| v.number(a) == Some(*found)));
        if options.is_empty() {
            let v = match seen.iter().find(|(other, _)| *other == all) {
                Some((_, v)) => *v,
                None => {
                    head.vars.push(Var { loc: shapes[slot].0, kind: Kind::Value });
                    arrivals.iter_mut().zip(&all).for_each(|(a, v)| a.vars.push(*v as i64));
                    seen.push((all.clone(), head.vars.len() - 1));
                    known.push(Value::Var(head.vars.len() - 1));
                    head.vars.len() - 1
                }
            };
            options.push(Value::Var(v));
        }
        shapes[slot].1 = options.into_iter().map(|value| Shape::Value { value, garbage }).collect();
    }
    let positions: Vec<usize> = (0..count).chain(head.vars.len()..head.vars.len() + fixed.len()).collect();
    for (e, all) in fixed {
        head.fixed.push(e);
        arrivals.iter_mut().zip(all).for_each(|(a, v)| a.vars.push(v));
    }

    // What is stored somewhere is likely to matter, such as a length less a variable.
    let mut stored: Vec<Term> = vec![];
    for shape in shapes.iter().filter_map(|(_, options)| options.first()) {
        if let Shape::Position(_, t) = shape
            && let t = (Term { plus: 0, ..t.clone() })
            && (t.vars.len() > 1 || t.len != 0)
            && !stored.contains(&t)
        {
            stored.push(t);
        }
    }
    let candidates = candidates(p, &positions, stored, &known, &arrivals, !head.fixed.is_empty());
    let mut draft = Draft { head, shapes, candidates, arrivals, used: vec![], paths: None };
    draft.choose();
    Some(draft)
}

/// Whether a fact could be about both. One that is about some position counted from the start
/// and another one counted from the end only seems right.
fn go_together(a: &Term, b: &Term) -> bool {
    a.vars.is_empty() || b.vars.is_empty() || a.len == b.len
}

/// Ways to write `found` with the variables there are.
fn combinations(variables: &[Vec<i64>], arrivals: &[Arrival], found: &[i64]) -> Vec<Term> {
    let mut parts: Vec<(Term, Vec<i64>)> = vec![(Term::default(), vec![0; found.len()])];
    for (i, v) in variables.iter().enumerate() {
        parts.push((Term::var(i), v.clone()));
        parts.push((Term::var(i).negated(), v.iter().map(|v| -v).collect()));
    }
    let single = parts.len();
    for i in 1..single {
        for j in i + 1..single {
            if (i - 1) / 2 != (j - 1) / 2 {
                let sum = parts[i].1.iter().zip(&parts[j].1).map(|(a, b)| a + b).collect();
                parts.push((parts[i].0.added(&parts[j].0), sum));
            }
        }
    }
    let mut all = vec![];
    for len in [0, 1, -1] {
        for (term, sum) in &parts {
            let rest = |i: usize| found[i] - sum[i] - len * arrivals[i].len;
            if rest(0).abs() <= FARTHEST && (0..found.len()).all(|i| rest(i) == rest(0)) {
                all.push(Term { len, plus: rest(0), ..term.clone() });
            }
        }
    }
    all.truncate(4);
    all
}

/// The places that hold a variable of `head` that no path from it uses: none reads it, and
/// it is still in its place only where a path ends at this head again, returns to a caller,
/// or leaves the loop.
/// They are left out of the head, where they hold anything. At O0, registers keep what the
/// last turn worked out, which gives a loop more variables than it has.
fn unused(p: &Problem, head: &Head, paths: &[Path]) -> BTreeSet<Loc> {
    let at_start = start_state(p, head);
    let mut all = BTreeSet::new();
    for (i, var) in head.vars.iter().enumerate() {
        let name = format!("h{:x}_t{i}", head.pc);
        let is = |n: &str| n == name;
        let used = paths.iter().any(|path| {
            // Back at this head, or back in a function that called this one, which keeps what
            // it needs where the call can't change it.
            let again = match path.end {
                End::Cut(pc) => pc == head.pc || pc >> 32 < head.pc >> 32,
                _ => true,
            };
            let in_place = |loc: Loc, value: &E| {
                let kept = loc == var.loc && again && read(&at_start, loc).is_some_and(|v| v.same(value));
                !kept && value.mentions(is)
            };
            path.cond.mentions(is)
                || path.state.lent.mentions(&is)
                || head.shapes.iter().any(|(loc, _)| read(&path.state, *loc).is_some_and(|v| in_place(*loc, &v)))
        });
        if !used {
            all.insert(var.loc);
        }
    }
    all
}

/// Whether two positions differ by more than one amount, so that one is not the other moved.
fn differ_any(xs: &[i64], ys: &[i64]) -> bool {
    xs.iter().zip(ys).any(|(x, y)| x - y != xs[0] - ys[0])
}

fn candidates(p: &Problem, positions: &[usize], stored: Vec<Term>, values: &[Value], arrivals: &[Arrival], halves: bool) -> Vec<Candidate> {
    let mut all = vec![];
    let mut push = |fact, covers| all.push(Candidate { fact, covers, alive: true });
    let numbers = |t: &Term| -> Vec<i64> { arrivals.iter().map(|a| t.number(a)).collect() };

    // Facts about positions alone.
    let mut plain = vec![Term::default(), Term::len()];
    plain.extend(positions.iter().map(|v| Term::var(*v)));
    let mut sums = vec![];
    for (i, a) in positions.iter().enumerate() {
        for b in &positions[i + 1..] {
            let sum = Term::var(*a).added(&Term::var(*b));
            if arrivals.iter().all(|x| sum.number(x) <= x.len) {
                sums.push(sum);
            }
        }
    }
    let with: Vec<(Term, Vec<i64>)> = plain.iter().chain(&sums).map(|t| (t.clone(), numbers(t))).collect();
    for (a, xs) in &with {
        for (b, ys) in &with {
            if a == b || a.vars.is_empty() && b.vars.is_empty() {
                continue;
            }
            // The second also says what the first does.
            let says = || Says::AtMost(a.clone(), b.clone());
            if xs.iter().zip(ys).all(|(x, y)| x <= y) {
                push(Fact::AtMost(a.clone(), b.clone()), Some((says(), vec![1])));
            }
            if xs.iter().zip(ys).all(|(x, y)| x < y) {
                push(Fact::Less(a.clone(), b.clone()), Some((says(), vec![3])));
            }
            if !a.vars.is_empty() && xs.iter().zip(ys).all(|(x, y)| x + 1 < *y) {
                push(Fact::Less(a.and(1), b.clone()), None);
            }
            // One that was moved on before the other is at most one ahead of it.
            let is_ahead = || xs.iter().zip(ys).any(|(x, y)| *x == y + 1);
            if !a.vars.is_empty() && !b.vars.is_empty() && xs.iter().zip(ys).all(|(x, y)| *x <= y + 1) && is_ahead() && differ_any(xs, ys) {
                push(Fact::AtMost(a.clone(), b.and(1)), None);
            }
            // Where a heap's first child is, which no sum or difference says.
            if a.vars.len() == 1 && b.vars.len() == 1 && a.len == 0 && b.len == 0 && b.plus == 0 && differ_any(xs, ys) {
                for c in [0, 1, -1] {
                    if xs.iter().zip(ys).all(|(x, y)| x + c == 2 * y + 1) {
                        push(Fact::Child(a.and(c), b.clone()), None);
                    }
                }
            }
            let differ = || xs.iter().zip(ys).any(|(x, y)| x - y != xs[0] - ys[0]);
            for odd in [0, 1] {
                if halves && a.vars < b.vars && xs.iter().zip(ys).all(|(x, y)| (x + odd - y) % 2 == 0) && differ() {
                    push(Fact::SameParity(a.and(odd), b.clone()), None);
                }
            }
        }
    }

    // Where ranges may start and end. Flags are not positions.
    let useful = |t: &Term| t.vars.is_empty() || arrivals.iter().any(|a| !(0..=1).contains(&t.number(a)));
    let mut ends: Vec<(Term, Vec<i64>)> = vec![];
    for t in plain.iter().chain(&sums).chain(&stored).filter(|t| useful(t)) {
        for c in if t.vars.is_empty() { &[0][..] } else { &[0, 1, -1] } {
            let (t, ns) = (t.and(*c), numbers(&t.and(*c)));
            if ends.iter().all(|(_, other)| *other != ns) {
                ends.push((t, ns));
            }
        }
    }

    let mut others: Vec<Value> = values.to_vec();
    others.extend(p.spec.params.iter().enumerate().filter(|(_, q)| **q == Param::Int(32)).map(|(i, _)| Value::Argument(i)));
    let mut elements: Vec<Vec<Option<u32>>> = vec![];
    // In a sorted slice, how elements compare with each other is known.
    let is_known = !p.writes_memory() && p.spec.property.as_ref().is_some_and(|property| property.needs_sorted);
    for t in ends.iter().filter(|(t, _)| !is_known && !t.vars.is_empty()).map(|(t, _)| Value::At(t.clone())) {
        let found: Vec<Option<u32>> = arrivals.iter().map(|a| t.number(a)).collect();
        if !elements.contains(&found) {
            elements.push(found);
            others.push(t);
        }
    }
    for value in &others {
        let other: Vec<Option<u32>> = arrivals.iter().map(|a| value.number(a)).collect();
        for order in Order::ALL {
            // Which elements are in this order, at each arrival. If the other value isn't there, none
            // is.
            let right: Vec<Vec<bool>> = arrivals
                .iter()
                .zip(&other)
                .map(|(a, other)| a.elements.iter().map(|e| other.is_some_and(|o| order.is(*e, o))).collect())
                .collect();
            for (from, xs) in &ends {
                for (to, ys) in ends.iter().filter(|(to, _)| go_together(from, to)) {
                    if matches!(value, Value::At(t) if !go_together(from, t) || !go_together(to, t)) {
                        continue;
                    }
                    let guards = if to.plus == 1 { &[false, true][..] } else { &[false] };
                    for guard in guards {
                        let positive = guard.then(|| to.and(-1));
                        let mut covers = Bits::default();
                        let itself = if let Value::At(t) = value { Some(t) } else { None };
                        let holds = right.iter().zip(xs.iter().zip(ys)).enumerate().all(|(n, (right, (x, y)))| {
                            let y = if *guard && *y <= 1 { *x } else { *y };
                            right.iter().enumerate().all(|(i, right)| {
                                let is_in = (*x..y).contains(&(i as i64));
                                // That an element equals itself goes without saying.
                                covers.push(is_in && Some(i as i64) != itself.as_ref().map(|t| t.number(&arrivals[n])));
                                right | !is_in
                            })
                        });
                        if holds && covers.any() {
                            let value = value.clone();
                            let says = Says::Compared(order, value.clone());
                            let (from, to) = (from.clone(), to.clone());
                            push(Fact::Range { from, to, positive, order, value }, Some((says, covers.words)));
                        }
                    }
                }
            }
        }
    }
    if !p.writes_memory() {
        return all;
    }

    // Order between elements.
    let nowhere: Vec<i64> = vec![-9; arrivals.len()];
    let mut skips: Vec<(Option<&Term>, &Vec<i64>)> = vec![(None, &nowhere)];
    skips.extend(ends.iter().filter(|(t, _)| !t.vars.is_empty()).map(|(t, n)| (Some(t), n)));
    let zero = Term::default();
    let mut found: Vec<Vec<u64>> = vec![];
    let mut sorted = |from: (&Term, &Vec<i64>), to: (&Term, &Vec<i64>), except: [(Option<&Term>, &Vec<i64>); 2], across: Option<(&Term, &Vec<i64>)>| {
        let mut covers = Bits::default();
        let holds = arrivals.iter().enumerate().all(|(n, a)| {
            let (x, y, skip, later) = (from.1[n], to.1[n], except[0].1[n], except[1].1[n]);
            let between = across.map(|t| t.1[n]);
            (0..a.len).all(|j| {
                (0..j).all(|i| {
                    let is_in = x <= i && j < y && i != skip && j != skip && j != later;
                    let is_in = is_in && between.is_none_or(|t| i < t && t <= j);
                    covers.push(is_in);
                    !is_in || a.elements[i as usize] <= a.elements[j as usize]
                })
            })
        });
        let terms = [Some(from.0), Some(to.0), except[0].0, except[1].0, across.map(|t| t.0)];
        let go_together = terms.iter().flatten().all(|a| terms.iter().flatten().all(|b| go_together(a, b)));
        if holds && go_together && covers.any() && !found.contains(&covers.words) {
            found.push(covers.words.clone());
            let fact = Fact::Sorted {
                from: from.0.clone(),
                to: to.0.clone(),
                except: (except[0].0.cloned(), except[1].0.cloned()),
                across: across.map(|t| t.0.clone()),
            };
            push(fact, Some((Says::InOrder, covers.words)));
        }
    };
    for (to, ys) in &ends {
        for (from, xs) in &ends {
            sorted((from, xs), (to, ys), [skips[0], skips[0]], None);
        }
        let from = (&zero, &vec![0; arrivals.len()]);
        for skip in &skips[1..] {
            sorted(from, (to, ys), [skips[0], *skip], None);
            sorted(from, (to, ys), [*skip, skips[0]], None);
        }
        for (t, ns) in &ends {
            sorted(from, (to, ys), [skips[0], skips[0]], Some((t, ns)));
        }
    }

    // Heaps: each element at most its parent, or for the children of a hole, its parent's. Each
    // position has two bits: for its own parent, and for the hole's.
    let mut heaps: Vec<Vec<u64>> = vec![];
    for (to, ys) in ends.iter().filter(|(t, _)| t.vars.is_empty() || t.len == 0) {
        for (from, xs) in &ends {
            for hole in &skips {
                let mut covers = Bits::default();
                let holds = arrivals.iter().enumerate().all(|(n, a)| {
                    let (x, y, h) = (xs[n], ys[n], hole.1[n]);
                    let e = |i: i64| a.elements[i as usize];
                    (1..a.len).all(|p| {
                        let up = (p - 1) / 2;
                        let is_in = p < y && x <= up;
                        let own = is_in && (hole.0.is_none() || up != h);
                        let of_hole = is_in && hole.0.is_some() && up == h && h >= 1 && x <= (h - 1) / 2;
                        covers.push(own);
                        covers.push(of_hole);
                        (!own || e(p) <= e(up)) && (!of_hole || e(p) <= e((h - 1) / 2))
                    })
                });
                if holds && covers.any() && !heaps.contains(&covers.words) {
                    heaps.push(covers.words.clone());
                    let fact = Fact::Heap { from: from.clone(), to: to.clone(), hole: hole.0.cloned() };
                    // From 0 and without a hole, it says the first is the largest, which those
                    // with holes don't, though between them they cover as much.
                    let top = hole.0.is_none() && from.vars.is_empty() && from.len == 0 && from.plus == 0;
                    let covers = if top { None } else { Some((Says::Heap, covers.words)) };
                    push(fact, covers);
                }
            }
        }
    }

    // How often each value occurs, compared with the start.
    let occurs = |all: &[u32], x: u32| all.iter().filter(|e| **e == x).count() as i64;
    let mut counts = |hole: Option<(&Term, &Value)>| {
        let holds = arrivals.iter().all(|a| {
            let (old, new) = match hole {
                None => (None, None),
                Some((t, value)) => match (Value::At(t.clone()).number(a), value.number(a)) {
                    (Some(old), Some(new)) => (Some(old), Some(new)),
                    _ => return false,
                },
            };
            a.original.iter().chain(&a.elements).chain(&new).all(|x| {
                let change = (new == Some(*x)) as i64 - (old == Some(*x)) as i64;
                occurs(&a.elements, *x) + change == occurs(&a.original, *x)
            })
        });
        if holds {
            push(Fact::Counts(hole.map(|(t, v)| (t.clone(), v.clone()))), None);
        }
        holds
    };
    if !counts(None) {
        for (t, _) in ends.iter().filter(|(t, _)| !t.vars.is_empty()) {
            for value in values {
                counts(Some((t, value)));
            }
        }
    }
    all
}

/// Finds an invariant for each loop, starting with the one at `at`, and where to cut paths.
pub fn invariants(p: &Problem, at: u64) -> Result<(Vec<Head>, BTreeSet<u64>), String> {
    let mut cuts = BTreeSet::from([at]);
    // For each head, the places that no path from it uses.
    let mut left_out: BTreeMap<u64, BTreeSet<Loc>> = BTreeMap::new();
    'again: loop {
        let (samples, own) = samples(p, &cuts)?;
        if !own.is_subset(&cuts) {
            cuts.extend(own);
            continue 'again;
        }
        let mut drafts: Vec<Draft> = vec![];
        let mut from_start: Option<Vec<Path>> = None;
        let mut rounds = 0;
        // Which paths have to be looked at again: from the start, or from a head.
        let mut dirty: Vec<Option<usize>> = vec![None];
        while let Some(from) = dirty.pop() {
            rounds += 1;
            if rounds > ROUNDS {
                return Err("found no pattern in its loops".into());
            }
            let kept = match from {
                None => from_start.take(),
                Some(h) => drafts[h].paths.take(),
            };
            let paths = match kept {
                Some(paths) => paths,
                None => match paths_from(p, from.map(|h| &drafts[h].head), &cuts) {
                    Ok(paths) => paths,
                    Err(Halt::Loop(pc)) => {
                        cuts.insert(pc);
                        continue 'again;
                    }
                    Err(_) => return Err("it has too many paths".into()),
                },
            };
            if let Some(h) = from {
                let head = &drafts[h].head;
                let found = unused(p, head, &paths);
                let known = left_out.entry(head.pc).or_default();
                if !found.is_subset(known) {
                    if std::env::var_os("RUSTLE_TRACE").is_some() {
                        eprintln!("unused at {}: {found:?}", p.describe(head.pc));
                    }
                    known.extend(found);
                    continue 'again;
                }
            }
            for path in &paths {
                if let End::Cut(pc) = path.end
                    && drafts.iter().all(|d| d.head.pc != pc)
                {
                    let pattern = || format!("found no pattern in the loop at {}", p.describe(pc));
                    dirty.push(Some(drafts.len()));
                    let none = BTreeSet::new();
                    let mut d = draft(p, &samples, pc, &path.state, left_out.get(&pc).unwrap_or(&none)).ok_or_else(pattern)?;
                    // What the head's paths don't use is better left out before guessing about it.
                    let mine = match paths_from(p, Some(&d.head), &cuts) {
                        Ok(paths) => paths,
                        Err(Halt::Loop(pc)) => {
                            cuts.insert(pc);
                            continue 'again;
                        }
                        Err(_) => return Err("it has too many paths".into()),
                    };
                    let found = unused(p, &d.head, &mine);
                    let known = left_out.entry(pc).or_default();
                    if !found.is_subset(known) {
                        if std::env::var_os("RUSTLE_TRACE").is_some() {
                            eprintln!("unused at {}: {found:?}", p.describe(pc));
                        }
                        known.extend(found);
                        continue 'again;
                    }
                    d.paths = Some(mine);
                    if std::env::var_os("RUSTLE_TRACE").is_some() {
                        let alive = d.candidates.iter().filter(|c| c.alive).count();
                        eprintln!("draft {} at {}: vars {:?}, {alive} guesses", drafts.len(), p.describe(pc), d.head.vars);
                    }
                    drafts.push(d);
                }
            }
            let mut changed = BTreeSet::new();
            // The candidates that Z3 didn't decide about, by head. With many wrong guesses around
            // it may take too long, so they are asked about again when no guess is wrong any more (decision d-9f67f728).
            let mut set_aside: BTreeSet<(usize, usize)> = BTreeSet::new();
            loop {
                let heads: Vec<Head> = drafts.iter().map(|d| copy(&d.head)).collect();
                let began = std::time::Instant::now();
                let later: Vec<About> = set_aside
                    .iter()
                    .filter_map(|(h, c)| Some(About::Fact(*h, drafts[*h].used.iter().position(|u| u == c)?)))
                    .collect();
                let (mut bad, undecided) = wrong(p, from.map(|h| &heads[h]), &paths, &heads, &later, SECONDS)?;
                let (facts, others): (Vec<About>, Vec<About>) = undecided.into_iter().partition(|a| matches!(a, About::Fact(..)));
                bad.extend(others);
                if bad.is_empty() && later.is_empty() {
                    // Without a proof, a guess is of no use.
                    bad = facts;
                } else {
                    if std::env::var_os("RUSTLE_TRACE").is_some() && !(facts.is_empty() && later.is_empty()) {
                        eprintln!("  set aside: {} and now {}", later.len(), facts.len());
                    }
                    if bad.is_empty() {
                        // Now about those that were set aside, with only good guesses around.
                        set_aside.clear();
                        continue;
                    }
                    set_aside.extend(facts.iter().filter_map(|a| if let About::Fact(h, i) = a { Some((*h, drafts[*h].used[*i])) } else { None }));
                }
                if std::env::var_os("RUSTLE_TRACE").is_some() {
                    let place = from.map_or("start".into(), |h| p.describe(heads[h].pc));
                    eprintln!("round {rounds}, from {place}, {} paths, {:.1} s: wrong {bad:?}", paths.len(), began.elapsed().as_secs_f64());
                    for b in &bad {
                        if let About::Fact(h, i) = b {
                            eprintln!("  wrong at head {h} ({}): {:?}", p.describe(heads[*h].pc), heads[*h].facts[*i]);
                        }
                    }
                }
                if bad.is_empty() {
                    break;
                }
                for about in bad {
                    match about {
                        About::Fact(h, i) => {
                            let d = &mut drafts[h];
                            d.candidates[d.used[i]].alive = false;
                            changed.insert((h, false));
                        }
                        About::Shape(h, i) => {
                            let loc = drafts[h].head.shapes[i].0;
                            let options = drafts[h].shapes.iter_mut().find(|(l, _)| *l == loc).unwrap();
                            options.1.remove(0);
                            changed.insert((h, true));
                        }
                        // Fewer facts can't help with this, and with all the guesses, Z3 may
                        // not decide it in time. The proof itself will.
                        About::Call(_) => {}
                        About::Other | About::Measures => return Err("a write is not of whole elements".into()),
                    }
                }
                for (h, _) in &changed {
                    drafts[*h].choose();
                }
                // It has to start over from a weaker state.
                if from.is_some_and(|from| changed.iter().any(|(h, _)| *h == from)) {
                    break;
                }
            }
            match from {
                None => from_start = Some(paths),
                Some(h) => drafts[h].paths = Some(paths),
            }
            for (h, shape) in changed {
                if shape {
                    drafts[h].paths = None;
                }
                if !dirty.contains(&Some(h)) {
                    dirty.push(Some(h));
                }
                // Facts that take the place of others haven't been checked on the way in.
                if !dirty.contains(&None) {
                    dirty.insert(0, None);
                }
                for other in 0..drafts.len() {
                    if !dirty.contains(&Some(other)) {
                        dirty.insert(0, Some(other));
                    }
                }
            }
        }
        let mut heads: Vec<Head> = drafts.iter().map(|d| copy(&d.head)).collect();
        let measures = measures(&drafts, &samples).ok_or("found nothing that shows that its loops end")?;
        heads.iter_mut().zip(measures).for_each(|(h, m)| h.measures = m);
        if std::env::var_os("RUSTLE_TRACE").is_some() {
            for (h, head) in heads.iter().enumerate() {
                eprintln!("guessed head {h} at {}, measures {:?}", p.describe(head.pc), head.measures);
                for (i, v) in head.vars.iter().enumerate() {
                    eprintln!("  t{i}: {v:?}");
                }
                for (i, e) in head.fixed.iter().enumerate() {
                    eprintln!("  t{}: fixed {e:?}", head.vars.len() + i);
                }
                for (loc, shape) in &head.shapes {
                    eprintln!("  {loc:?} = {shape:?}");
                }
                for (i, fact) in head.facts.iter().enumerate() {
                    eprintln!("  {i}: {fact:?}");
                }
            }
        }
        return Ok((heads, cuts));
    }
}

fn copy(h: &Head) -> Head {
    let (vars, fixed, shapes) = (h.vars.clone(), h.fixed.clone(), h.shapes.clone());
    Head { pc: h.pc, vars, fixed, shapes, facts: h.facts.clone(), measures: h.measures.clone() }
}

/// The variables that a fact compares with something. Any other can hold anything, such as what a
/// call left in a register, however small it is in the samples (decision d-2fb213bb).
fn has_facts(head: &Head) -> BTreeSet<usize> {
    let compared = head.facts.iter().filter_map(|fact| match fact {
        Fact::AtMost(a, b) | Fact::Less(a, b) => Some([a, b]),
        _ => None,
    });
    compared.flatten().flat_map(|t| &t.vars).map(|(v, _)| *v).collect()
}

/// Measures that get smaller from each head to the next, for each head.
fn measures(drafts: &[Draft], samples: &[Sample]) -> Option<Vec<Vec<Term>>> {
    // Each step from one head to the next: the heads, and the numbers of the arrivals at each.
    let mut steps: Steps = BTreeMap::new();
    let mut counts = vec![0; drafts.len()];
    for sample in samples {
        let mut last: Option<(usize, usize)> = None;
        for (pc, _) in &sample.arrivals {
            let Some(h) = drafts.iter().position(|d| d.head.pc == *pc) else { continue };
            let now = (h, counts[h]);
            counts[h] += 1;
            if let Some(last) = last {
                steps.entry((last.0, h)).or_default().push((last.1, now.1));
            }
            last = Some(now);
        }
    }
    let options: Vec<Vec<(Term, Vec<i64>)>> = drafts
        .iter()
        .map(|d| {
            let known = has_facts(&d.head);
            let of_values = |v: &usize| d.head.vars.get(*v).is_none_or(|var| var.kind != Kind::Value && known.contains(v));
            let count = d.head.vars.len() + d.head.fixed.len();
            let singles: Vec<Term> = (0..count).filter(of_values).map(Term::var).collect();
            let mut terms = singles.clone();
            terms.extend(singles.iter().map(|t| Term::len().added(&t.negated())));
            for a in &singles {
                for b in singles.iter().filter(|b| *b != a) {
                    terms.push(a.added(&b.negated()));
                    terms.push(a.added(b));
                }
            }
            let mut all: Vec<(Term, Vec<i64>)> = vec![];
            for t in terms {
                for t in [t.clone(), t.and(1)] {
                    let ns: Vec<i64> = d.arrivals.iter().map(|a| t.number(a)).collect();
                    if ns.iter().all(|n| *n >= 0) && all.iter().all(|(_, other)| *other != ns) {
                        all.push((t, ns));
                        break;
                    }
                }
            }
            all
        })
        .collect();

    let mut result: Vec<Vec<Term>> = vec![vec![]; drafts.len()];
    loop {
        // Heads that can't be reached again from each other are in some order.
        let reach = reachable(&steps.keys().copied().collect(), drafts.len());
        for (h, measures) in result.iter_mut().enumerate() {
            let after = (0..drafts.len()).filter(|to| reach[h][*to] && !reach[*to][h]).count();
            measures.push(Term::plus(after as i64));
        }
        steps.retain(|(a, b), _| reach[*b][*a]);
        let Some(((first, _), _)) = steps.first_key_value() else { return Some(result) };
        let group: Vec<usize> =
            (0..drafts.len()).filter(|h| h == first || reach[*first][*h] && reach[*h][*first]).collect();
        let chosen = best(&group, &steps, &options)?;
        for (h, measures) in result.iter_mut().enumerate() {
            let term = group.iter().position(|g| *g == h).map(|i| options[h][chosen[i]].0.clone());
            measures.push(term.unwrap_or_default());
        }
        // What is left are the steps that don't make this one smaller.
        let numbers = |h: usize| group.iter().position(|g| *g == h).map(|i| &options[h][chosen[i]].1);
        for ((from, to), pairs) in &mut steps {
            if let (Some(from), Some(to)) = (numbers(*from), numbers(*to)) {
                pairs.retain(|(a, b)| to[*b] >= from[*a]);
            }
        }
        steps.retain(|_, pairs| !pairs.is_empty());
    }
}

fn reachable(steps: &BTreeSet<(usize, usize)>, count: usize) -> Vec<Vec<bool>> {
    let mut reach = vec![vec![false; count]; count];
    steps.iter().for_each(|(a, b)| reach[*a][*b] = true);
    for via in 0..count {
        for a in 0..count {
            for b in 0..count {
                reach[a][b] |= reach[a][via] && reach[via][b];
            }
        }
    }
    reach
}

type Options = [Vec<(Term, Vec<i64>)>];

type Steps = BTreeMap<(usize, usize), Vec<(usize, usize)>>;

/// Which measure to use for each head of the group, such that no step makes it larger, and as
/// many as possible make it smaller.
fn best(group: &[usize], steps: &Steps, options: &Options) -> Option<Vec<usize>> {
    let mut found: Option<(Vec<usize>, usize)> = None;
    let mut work: Vec<Vec<usize>> = vec![vec![]];
    while let Some(chosen) = work.pop() {
        let numbers = |h: usize| {
            let i = group.iter().position(|g| *g == h)?;
            chosen.get(i).map(|n| &options[h][*n].1)
        };
        let known = || steps.iter().filter_map(|((from, to), pairs)| Some((numbers(*from)?, numbers(*to)?, pairs)));
        if !known().all(|(from, to, pairs)| pairs.iter().all(|(a, b)| to[*b] <= from[*a])) {
            continue;
        }
        if chosen.len() < group.len() {
            let next = options[group[chosen.len()]].len();
            work.extend((0..next).rev().map(|n| [&chosen[..], &[n]].concat()));
            continue;
        }
        let smaller = known().map(|(from, to, pairs)| pairs.iter().filter(|(a, b)| to[*b] < from[*a]).count()).sum();
        if smaller > found.as_ref().map_or(0, |f| f.1) {
            found = Some((chosen, smaller));
        }
    }
    found.map(|f| f.0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::Arch;

    #[test]
    fn a_measure_is_only_about_what_is_known() {
        // Three positions on each arrival at one loop. The first gets smaller each time, but no fact
        // is about it. Only the sum of the others does too.
        let seen = [[9, 5, 1], [8, 4, 1], [7, 4, 0], [6, 3, 0]];
        let state = State::unknown(Arch::Aarch64, "a");
        let arrival = |vars: &[i64; 3]| Arrival {
            state: state.clone(),
            len: 9,
            start: 0,
            args: vec![],
            elements: vec![],
            original: vec![],
            vars: vars.to_vec(),
        };
        let var = |r| Var { loc: Loc::Reg(r), kind: Kind::Position(Scale::Plain) };
        let facts = vec![Fact::AtMost(Term::var(1), Term::len()), Fact::Less(Term::var(2), Term::var(1))];
        let head = Head { pc: 4, vars: (0..3).map(var).collect(), fixed: vec![], shapes: vec![], facts, measures: vec![] };
        let arrivals = seen.iter().map(arrival).collect();
        let draft = Draft { head, shapes: vec![], candidates: vec![], arrivals, used: vec![], paths: None };
        let arrivals = seen.iter().map(|_| (4, state.clone())).collect();
        let sample = Sample { env: Default::default(), arrivals, start: 0, args: vec![], original: vec![] };
        let found = measures(&[draft], &[sample]).expect("the sum of the last two gets smaller");
        assert!(found[0].iter().all(|t| t.vars.iter().all(|(v, _)| *v != 0)), "{found:?}");
    }

    #[test]
    fn a_position_may_be_one_ahead() {
        let code = crate::code::Code::default();
        let spec = crate::specs::SPECS.iter().find(|s| s.name == "quicksort").expect("it has a spec");
        let problem = Problem::new(Arch::Aarch64, &code, spec, "a");
        let is_guessed = |seen: &[[i64; 2]]| {
            let arrival = |vars: &[i64; 2]| Arrival {
                state: State::unknown(Arch::Aarch64, "a"),
                len: 9,
                start: 0,
                args: vec![0; spec.params.len()],
                elements: vec![0; 9],
                original: vec![0; 9],
                vars: vars.to_vec(),
            };
            let arrivals: Vec<Arrival> = seen.iter().map(arrival).collect();
            let all = candidates(&problem, &[0, 1], vec![], &[], &arrivals, false);
            all.iter().any(|c| matches!(&c.fact, Fact::AtMost(a, b) if *a == Term::var(0) && *b == Term::var(1).and(1)))
        };
        assert!(is_guessed(&[[1, 0], [1, 1], [2, 3]]));
        // Never one ahead, two ahead, and always one ahead, which makes it the other one moved.
        assert!(!is_guessed(&[[0, 0], [1, 1], [2, 3]]));
        assert!(!is_guessed(&[[2, 0], [1, 1], [2, 3]]));
        assert!(!is_guessed(&[[1, 0], [2, 1], [4, 3]]));
    }
}
