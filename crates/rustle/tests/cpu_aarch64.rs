//! Compares the aarch64 semantics with the processor that runs this test.
#![cfg(all(target_arch = "aarch64", target_os = "linux"))]

use rustle::arch::memory::Region;
use rustle::arch::{Arch, State};
use rustle::build::Opt;
use rustle::cases::Case;
use rustle::corrupt::{self, Accepted};
use rustle::exec::{self, End, Instances, Loops};
use rustle::expr::{E, Env, applied};
use rustle::objfile;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::arch::asm;

/// For each optimization level.
const THREADS: u64 = 6;

const RET: u32 = 0xd65f_03c0;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// Mostly values near the edges of a type, where flags change.
    fn value(&mut self) -> u64 {
        const EDGES: [u64; 8] =
            [0, 1, u64::MAX, 1 << 63, (1 << 63) - 1, 1 << 31, (1 << 31) - 1, u32::MAX as u64];
        let r = self.next();
        match r % 4 {
            0 => self.next(),
            1 => (r >> 32) % 70,
            _ => EDGES[(r >> 8) as usize % 8].wrapping_add((r >> 16) % 3).wrapping_sub(1),
        }
    }
}

/// Memory that code can be placed in and run.
struct Page {
    start: *mut u8,
    size: usize,
    /// Where to start, from the beginning.
    entry: usize,
}

impl Page {
    fn new() -> Page {
        Page::with_size(4096)
    }

    fn with_size(size: usize) -> Page {
        let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS;
        let p = unsafe { libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ, flags, -1, 0) };
        assert_ne!(p, libc::MAP_FAILED);
        Page { start: p.cast(), size, entry: 0 }
    }

    /// Places `code`, which must use only X0-X7, V0-V7, the flags and the stack, and end by returning.
    fn load(&self, code: &[u8]) {
        unsafe extern "C" {
            fn __clear_cache(start: *mut u8, end: *mut u8);
        }
        assert!(code.len() <= self.size);
        unsafe {
            assert_eq!(libc::mprotect(self.start.cast(), self.size, libc::PROT_READ | libc::PROT_WRITE), 0);
            self.start.copy_from_nonoverlapping(code.as_ptr(), code.len());
            assert_eq!(libc::mprotect(self.start.cast(), self.size, libc::PROT_READ | libc::PROT_EXEC), 0);
            __clear_cache(self.start, self.start.add(code.len()));
        }
    }

    /// Runs the loaded code. It gets `sp` as its stack pointer, and this returns the final one.
    /// `vectors` are V0 to V7.
    fn run(&self, regs: &mut [u64; 8], vectors: &mut [u128; 8], nzcv: &mut u64, mut sp: u64) -> u64 {
        unsafe {
            asm!(
                "msr nzcv, x22",
                "mov x24, sp",
                "mov sp, x23",
                "ldp q0, q1, [x25]",
                "ldp q2, q3, [x25, #32]",
                "ldp q4, q5, [x25, #64]",
                "ldp q6, q7, [x25, #96]",
                "ldp x0, x1, [x20]",
                "ldp x2, x3, [x20, #16]",
                "ldp x4, x5, [x20, #32]",
                "ldp x6, x7, [x20, #48]",
                "blr x21",
                "mov x23, sp",
                "mov sp, x24",
                "mrs x22, nzcv",
                "stp x0, x1, [x20]",
                "stp x2, x3, [x20, #16]",
                "stp x4, x5, [x20, #32]",
                "stp x6, x7, [x20, #48]",
                "stp q0, q1, [x25]",
                "stp q2, q3, [x25, #32]",
                "stp q4, q5, [x25, #64]",
                "stp q6, q7, [x25, #96]",
                in("x20") regs.as_mut_ptr(),
                in("x21") self.start.add(self.entry),
                inout("x22") *nzcv,
                inout("x23") sp,
                out("x24") _,
                in("x25") vectors.as_mut_ptr(),
                clobber_abi("C"),
            );
        }
        sp
    }
}

fn bytes(insns: &[u32]) -> Vec<u8> {
    insns.iter().flat_map(|i| i.to_le_bytes()).collect()
}

/// Memory for the code under test to use as its stack.
#[repr(align(16))]
struct Stack([u8; 1 << 16]);

/// In tests of memory, how much of the stack is in use, and how much of it has known
/// contents. That is more, for instructions that lower SP and then load.
const FRAME: usize = 256;
const KNOWN: usize = FRAME + 1280;

/// What memory the code under test uses.
#[derive(Clone, Copy, PartialEq)]
enum Memory {
    None,
    /// SP and X6 point into a stack frame with random contents. X5 is a small known number.
    Stack,
    /// X6 points to the middle of `LENT` bytes that were lent. X5 is a small unknown number.
    Lent,
}

const LENT: usize = 256;

#[derive(PartialEq)]
enum Outcome {
    Match,
    NotModelled,
    /// The model says that it must not happen, so the processor isn't asked.
    Fault,
}

/// Runs `insns` on the model and the processor from random states.
fn compare(page: &Page, rng: &mut Rng, insns: &[u32], rounds: usize, memory: Memory) -> Outcome {
    let code = bytes(insns);
    let mut entry = State::unknown(Arch::Aarch64, "s");
    let small = (rng.next() % 9).wrapping_sub(4);
    if memory == Memory::Lent {
        let start = entry.regs[6].sub(&E::konst(LENT as u128 / 2, 64));
        entry.lent.regions = Rc::new(vec![Region { start, size: E::konst(LENT as u128, 64), writable: true }]);
    }
    if memory == Memory::Stack {
        entry.regs[5] = E::konst(small as u128, 64);
        let sp = entry.regs[31].clone();
        entry.regs[31] = sp.sub(&E::konst(FRAME as u128, 64));
        entry.regs[6] = sp.sub(&E::konst(FRAME as u128 / 2, 64));
        for i in (0..KNOWN).step_by(8) {
            entry.poke(i as i64 - KNOWN as i64, &E::var(format!("m{i}"), 64));
        }
    }
    let code = code.into();
    let instances = RefCell::new(Instances::new(&code));
    let paths = exec::run(Arch::Aarch64, &instances, &entry, (0, entry.clone()), Loops::Cut(&BTreeSet::new()));
    let paths = paths.expect("there are no loops");
    if paths.iter().any(|p| matches!(p.end, End::Unsupported(_))) {
        return Outcome::NotModelled;
    }
    let mut lent = [0u64; LENT / 8];
    let lent_start = lent.as_mut_ptr() as u64;
    let mut outcome = Outcome::Fault;
    let mut stack = Box::new(Stack([0; 1 << 16]));
    let top = stack.0.as_ptr() as u64 + (1 << 15);
    page.load(&code.bytes);
    for _ in 0..rounds {
        let mut before: [u64; 8] = std::array::from_fn(|_| rng.value());
        let nzcv = (rng.next() & 0xf) << 28;
        let mut env = Env::from([("s_r31".to_string(), top as u128)]);
        let known = (1 << 15) - KNOWN..1 << 15;
        let mut sp = top;
        if memory != Memory::None {
            before[5] = small;
        }
        if memory == Memory::Lent {
            before[5] = (rng.next() % 17).wrapping_sub(8);
            before[6] = lent_start + LENT as u64 / 2;
            lent = std::array::from_fn(|_| rng.next());
            for (i, byte) in lent.iter().flat_map(|v| v.to_le_bytes()).enumerate() {
                env.insert(applied("mem", lent_start as u128 + i as u128), byte as u128);
            }
        }
        if memory == Memory::Stack {
            sp -= FRAME as u64;
            before[6] = top - FRAME as u64 / 2;
            for (i, bytes) in stack.0[known.clone()].chunks_mut(8).enumerate() {
                let value = rng.next();
                bytes.copy_from_slice(&value.to_le_bytes());
                env.insert(format!("m{}", i * 8), value as u128);
            }
        }
        for (i, v) in before.iter().enumerate() {
            env.insert(format!("s_r{i}"), *v as u128);
        }
        let vectors_before: [u128; 8] = std::array::from_fn(|_| (rng.value() as u128) << 64 | rng.value() as u128);
        for (i, v) in vectors_before.iter().enumerate() {
            env.insert(format!("s_v{i}"), *v);
        }
        for f in 0..4 {
            env.insert(format!("s_f{f}"), (nzcv >> (31 - f)) as u128 & 1);
        }

        let taken: Vec<_> = paths.iter().filter(|p| p.cond.eval(&env) == Some(1)).collect();
        assert_eq!(taken.len(), 1, "{insns:08x?} takes {} paths", taken.len());
        if matches!(taken[0].end, End::Fault(_)) {
            continue;
        }
        outcome = Outcome::Match;
        let get = |e: &E| e.eval(&env).expect("depends only on what is set above") as u64;
        let end = &taken[0].state;
        let model: [u64; 8] = std::array::from_fn(|i| get(&end.regs[i]));
        let model_nzcv = (0..4).fold(0, |acc, f| acc | get(&end.flags[f]) << (31 - f));

        let (mut real, mut real_vectors, mut real_nzcv) = (before, vectors_before, nzcv);
        let real_sp = page.run(&mut real, &mut real_vectors, &mut real_nzcv, sp);
        let context = format!("on {insns:08x?} from {before:x?}, nzcv {nzcv:x}, sp {sp:x}");
        assert_eq!(
            (model, model_nzcv, get(&end.regs[31])),
            (real, real_nzcv, real_sp),
            "model (left) and processor differ {context}"
        );
        for (i, real) in real_vectors.iter().enumerate() {
            let model = end.vectors[i].eval(&env).expect("depends only on what is set above");
            assert_eq!(model, *real, "V{i} {context}, vectors {vectors_before:x?}");
        }
        if memory == Memory::Lent {
            for i in 0..LENT {
                // SAFETY: the code changed this behind the compiler's back.
                let real = unsafe { (lent_start as *const u8).add(i).read_volatile() };
                let at = E::konst(lent_start as u128 + i as u128, 64);
                assert_eq!(get(&end.lent.byte(&at)), real as u64, "lent memory at {i} {context}");
            }
        }
        if memory == Memory::Stack {
            // The model forgets what is below the final stack pointer.
            for i in (0..KNOWN).step_by(8) {
                if let Some(value) = end.peek(i as i64 - KNOWN as i64, 8) {
                    // SAFETY: the code changed this behind the compiler's back.
                    let real = unsafe { (&raw const stack.0[known.start + i]).cast::<u64>().read_volatile() };
                    assert_eq!(get(&value), real, "memory at {i} {context}");
                }
            }
        }
    }
    outcome
}

#[test]
fn instructions_match_the_processor() {
    // Name, bits that are fixed, their values, and whether register 31 may be used. It
    // may not where it can mean SP. All other bits are random.
    let classes: &[(&str, u32, u32, bool)] = &[
        ("add/sub immediate", 0x1f80_0000, 0x1100_0000, false),
        ("logical immediate", 0x1f80_0000, 0x1200_0000, false),
        ("move wide", 0x1f80_0000, 0x1280_0000, true),
        ("bitfield", 0x1f80_0000, 0x1300_0000, true),
        ("logical shifted", 0x1f00_0000, 0x0a00_0000, true),
        ("add/sub shifted", 0x1f20_0000, 0x0b00_0000, true),
        ("add/sub extended", 0x1fe0_0000, 0x0b20_0000, false),
        ("extract", 0x7fa0_0000, 0x1380_0000, true),
        ("adc/sbc", 0x1fe0_fc00, 0x1a00_0000, true),
        ("ccmp", 0x3fe0_0410, 0x3a40_0000, true),
        ("csel", 0x3fe0_0800, 0x1a80_0000, true),
        ("vector add, sub", 0x9f20_fc00, 0x0e20_8400, false),
        ("vector logic", 0x9f20_fc00, 0x0e20_1c00, false),
        ("vector sum of lanes", 0xbf3f_fc00, 0x0e31_b800, false),
        ("vector immediate", 0x9ff8_0c00, 0x0f00_0400, true),
        ("vector lanes", 0xbfe0_8400, 0x0e00_0400, false),
        ("vector to and from general", 0x7fbe_fc00, 0x1e26_0000, false),
        ("variable shift", 0x7fe0_f000, 0x1ac0_2000, true),
        ("division", 0x7fe0_fc00, 0x1ac0_0800, true),
        ("multiply and add", 0x7fe0_0000, 0x1b00_0000, true),
        ("high half of a product", 0xff60_fc00, 0x9b40_7c00, true),
        ("vector count of bits", 0xbfff_fc00, 0x0e20_5800, false),
        ("vector long sum of lanes", 0xbf3f_fc00, 0x2e30_3800, false),
    ];
    let check = &|seed: usize, (name, mask, value, allow_31): (&str, u32, u32, bool)| {
        let page = Page::new();
        let mut rng = Rng(seed as u64 + 1);
        let mut modelled = 0;
        for _ in 0..20_000 {
            let mut insn = rng.next() as u32;
            // Only CCMP and move wide have other things in these fields, which this restricts a
            // little. Bitfield and logical immediates keep all of their constants.
            let mut fields = vec![0, 5];
            if value & 0x1c00_0000 != 0x1000_0000 || name == "extract" || name.starts_with("vector add") || name.starts_with("vector logic") {
                fields.push(16);
            }
            if name.starts_with("multiply") {
                fields.push(10);
            }
            if name == "vector immediate" {
                // Here is a part of the constant instead of a register.
                fields.pop();
            }
            for lo in fields {
                let r = rng.next() as u32 % if allow_31 { 9 } else { 8 };
                insn = insn & !(31 << lo) | (if r == 8 { 31 } else { r }) << lo;
            }
            insn = insn & !mask | value;
            modelled += (compare(&page, &mut rng, &[insn, RET], 4, Memory::None) == Outcome::Match) as u32;
        }
        println!("{name}: {modelled} random instructions match");
        assert!(modelled > 2_000, "{name}: only {modelled} were modelled");
    };
    std::thread::scope(|s| {
        for (seed, &class) in classes.iter().enumerate() {
            s.spawn(move || check(seed, class));
        }
    });
}

/// A random load or store, whose base is X6, or SP if `on_stack`.
fn load_or_store(rng: &mut Rng, (name, mask, value, zero): (&str, u32, u32, u32), on_stack: bool) -> u32 {
    let r = rng.next();
    let mut insn = (r as u32 & !mask & !zero) | value;
    let base = if on_stack && r >> 32 & 1 == 0 { 31 } else { 6 };
    insn = insn & !(31 << 5) | base << 5;
    // What is loaded or stored is X0 to X4 or the zero register, so the addresses stay, or V0 to V5.
    let data = |r: u64| if r % 6 == 5 && value >> 26 & 1 == 0 { 31 } else { r as u32 % 6 };
    insn = insn & !31 | data(r >> 33 & 0xff);
    if name.starts_with("pair") {
        insn = insn & !(31 << 10) | data(r >> 41 & 0xff) << 10;
    }
    if name.starts_with("register") {
        insn = insn & !(31 << 16) | (if r >> 50 & 7 == 0 { 31 } else { 5 }) << 16;
    }
    insn
}

/// Name, bits that are fixed, their values, and where the offset is, if some of its high
/// bits have to be zero for enough accesses to stay in range.
const ACCESSES: [(&str, u32, u32, u32); 8] = [
    ("scaled", 0x3f00_0000, 0x3900_0000, 0x3f << 16),
    ("unscaled, pre and post", 0x3f20_0000, 0x3800_0000, 0),
    ("pair", 0x3e00_0000, 0x2800_0000, 0),
    ("register offset", 0x3f20_0c00, 0x3820_0800, 0),
    ("scaled vector", 0x3f00_0000, 0x3d00_0000, 0x3f << 16),
    ("unscaled vector, pre and post", 0x3f20_0000, 0x3c00_0000, 0),
    ("pair of vectors", 0x3e00_0000, 0x2c00_0000, 0),
    ("register offset vector", 0x3f20_0c00, 0x3c20_0800, 0),
];

/// Whatever vector instruction the model takes, it has to be right about. One that the
/// processor doesn't have would crash this.
#[test]
fn random_vector_instructions_match_the_processor() {
    std::thread::scope(|s| {
        for seed in 0..8 {
            s.spawn(move || {
                let page = Page::new();
                let mut rng = Rng(seed + 300);
                let mut matched = 0;
                for _ in 0..200_000 {
                    // Registers 0 to 7, in all three fields.
                    let insn = rng.next() as u32 & !(0x18 << 16 | 0x18 << 5 | 0x18) | 0x0e00_0000;
                    if insn & 0x3a00_0000 == 0x2800_0000 || insn & 0x3a00_0000 == 0x3800_0000 {
                        continue; // Loads and stores, which are tested below.
                    }
                    matched += (compare(&page, &mut rng, &[insn, RET], 2, Memory::None) == Outcome::Match) as u32;
                }
                println!("{matched} of any vector instructions match");
                assert!(matched > 500);
            });
        }
    });
}

#[test]
fn loads_and_stores_match_the_processor() {
    let check = &|seed: usize, class: (&str, u32, u32, u32), memory: Memory| {
        let page = Page::new();
        let mut rng = Rng(seed as u64 + 100);
        let (mut matched, mut faults) = (0, 0);
        for _ in 0..12_000 {
            let insn = load_or_store(&mut rng, class, memory == Memory::Stack);
            match compare(&page, &mut rng, &[insn, RET], 4, memory) {
                Outcome::Match => matched += 1,
                Outcome::Fault => faults += 1,
                Outcome::NotModelled => {}
            }
        }
        let place = if memory == Memory::Stack { "the stack" } else { "lent memory" };
        println!("{} in {place}: {matched} random instructions match, {faults} go outside", class.0);
        assert!(matched > 1_000, "{} in {place}: only {matched} were compared", class.0);
    };
    std::thread::scope(|s| {
        for (seed, class) in ACCESSES.into_iter().enumerate() {
            s.spawn(move || check(seed, class, Memory::Stack));
            s.spawn(move || check(seed + 10, class, Memory::Lent));
        }
    });
}

/// Several accesses in a row, which often overlap in part, at addresses that aren't known.
#[test]
fn overlapping_accesses_match_the_processor() {
    std::thread::scope(|s| {
        for seed in 0..8 {
            s.spawn(move || {
                let page = Page::new();
                let mut rng = Rng(seed + 200);
                let mut matched = 0;
                while matched < 400 {
                    // Offsets of at most 15 bytes, by X5 in half of the cases.
                    let mut insns: Vec<u32> = (0..5)
                        .map(|_| {
                            let r = rng.next();
                            if r >> 60 & 1 == 0 {
                                load_or_store(&mut rng, ("register", 0x3f20_fc00, 0x3820_6800, 0), false)
                            } else {
                                load_or_store(&mut rng, ("unscaled", 0x3f20_0c00, 0x3800_0000, 0x1f << 16), false)
                            }
                        })
                        .collect();
                    insns.push(RET);
                    matched += (compare(&page, &mut rng, &insns, 4, Memory::Lent) == Outcome::Match) as u32;
                }
            });
        }
    });
}

/// Loads a vector register, and stores all or part of it elsewhere.
#[test]
fn vector_copies_match_the_processor() {
    let page = Page::new();
    let mut rng = Rng(3);
    let mut matched = 0;
    // The size and high opcode bit of B, H, S, D and Q registers.
    let sizes: [u32; 5] = [0, 1 << 30, 2 << 30, 3 << 30, 1 << 23];
    for load in sizes {
        for store in sizes {
            for _ in 0..200 {
                let mut offset = || (rng.next() as u32 & 0x7f) << 12;
                let code = [0x3c40_00c2 | load | offset(), 0x3c00_00c2 | store | offset(), RET];
                matched += (compare(&page, &mut rng, &code, 4, Memory::Lent) == Outcome::Match) as u32;
            }
        }
    }
    println!("{matched} copies through vector registers match");
    assert!(matched > 4_000);
}

#[test]
fn branches_match_the_processor() {
    // The branch skips `mov x7, #1; ret` to reach `mov x7, #2; ret`.
    let page = Page::new();
    let mut rng = Rng(2);
    let mut check = |branch: u32| {
        let code = [branch, 0xd280_0027, RET, 0xd280_0047, RET];
        let outcome = compare(&page, &mut rng, &code, 50, Memory::None);
        assert!(outcome == Outcome::Match, "{branch:08x} is not modelled");
    };
    check(0x1400_0003);
    for cond in 0..16 {
        check(0x5400_0060 | cond);
    }
    for wide in [0, 1 << 31] {
        for nonzero in [0, 1 << 24] {
            check(0x3400_0060 | wide | nonzero);
            for bit in 0..32 {
                check(0x3600_0060 | wide | nonzero | bit << 19);
            }
        }
    }
}

/// Flips each bit of the subjects and of what they call. Where Rustle still finds the code
/// correct, the processor has to agree, or Rustle has accepted a broken binary.
fn accepted_corruptions_are_harmless(opt: Opt) {
    corrupt::sweep(Arch::Aarch64, opt, THREADS, |seed| {
        let mut page = Page::with_size(1 << 19);
        let mut rng = Rng(seed);
        let stack = Box::new(Stack([0; 1 << 16]));
        move |accepted: &Accepted| {
            let (spec, context) = (accepted.spec, &accepted.what);
            let sp = stack.0.as_ptr() as u64 + (1 << 15);
            page.load(&objfile::load(accepted.file, page.start as u64).unwrap());
            page.entry = accepted.address as usize;
            for round in 0..500 {
                let mut buffer = [0u64; 64];
                let start = buffer.as_mut_ptr() as u64;
                let (mut random, mut free) = (Rng(rng.next()), start + 16);
                let case = Case::new(spec, round % 21, round % 3 == 0, &mut || random.next(), &mut || rng.value(), &mut |_, size| {
                    let at = free;
                    free = (at + size as u64 + 7) & !7;
                    at
                });
                assert!(free + 16 <= start + 512);
                let mut want = [0xa5u8; 512];
                want.iter().enumerate().for_each(|(i, b)| unsafe { (start as *mut u8).add(i).write_volatile(*b) });
                for (_, at, before) in &case.memory {
                    for (i, b) in before.iter().enumerate() {
                        unsafe { (*at as *mut u8).add(i).write_volatile(*b) };
                    }
                }
                let mut regs: [u64; 8] = std::array::from_fn(|i| case.regs.get(i).copied().unwrap_or_else(|| rng.value()));
                let end = page.run(&mut regs, &mut [rng.next() as u128; 8], &mut (rng.next() & 0xf << 28), sp);
                let result = if spec.ret == 32 { regs[0] as u32 as u64 } else { regs[0] };
                assert_eq!(end, sp, "{context}");
                let got: [u8; 512] = std::array::from_fn(|i| unsafe { (start as *const u8).add(i).read_volatile() });
                let mut after = vec![];
                for (_, at, before) in &case.memory {
                    let place = (at - start) as usize..(at - start) as usize + before.len();
                    after.push(got[place.clone()].to_vec());
                    want[place.clone()].copy_from_slice(&got[place]);
                }
                assert!(case.accepts(result, &after), "{context}: from {:x?} to {result:#x}, {after:x?}", case.memory);
                assert_eq!(got, want, "memory around it after {context}");
            }
        }
    });
}

#[test]
fn accepted_corruptions_are_harmless_at_o0() {
    accepted_corruptions_are_harmless(Opt::O0);
}

#[test]
fn accepted_corruptions_are_harmless_at_o3() {
    accepted_corruptions_are_harmless(Opt::O3);
}

#[test]
fn accepted_corruptions_are_harmless_at_o3_without_simd() {
    accepted_corruptions_are_harmless(Opt::O3Scalar);
}
