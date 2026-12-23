//! Compares the x86-64 semantics with QEMU's, on any host. QEMU is an independent
//! implementation, but it is not a processor.

use rustle::arch::memory::Region;
use rustle::arch::{Arch, Next, State};
use rustle::build::Opt;
use rustle::cases::Case;
use rustle::corrupt::{self, Accepted};
use rustle::expr::{E, Env, applied};
use rustle::objfile;
use std::cell::Cell;
use std::rc::Rc;
use unicorn_engine::{Arch as UcArch, Mode, Prot, RegisterX86, Unicorn};

/// For each optimization level.
const THREADS: u64 = 6;

const CODE: u64 = 0x10000;
const STACK: u64 = 0x20000;
/// The stack pointer at entry, in tests that use memory.
const TOP: u64 = STACK + 0x8000;
/// In those tests, how much of the stack is in use, and how much of it is known. The
/// difference is the red zone.
const FRAME: i64 = 256;
const KNOWN: i64 = FRAME + 128;
/// Memory that is lent to the code under test.
const LENT: u64 = 0x40000;
const LENT_SIZE: u64 = 256;
/// Where whole executables are.
const PROGRAM: u64 = 0x100000;
const PROGRAM_SIZE: u64 = 0x40000;
/// Where the return address points.
const DONE: u64 = CODE + 0x800;

use RegisterX86 as R;
const REGS: [R; 16] = [
    R::RAX, R::RCX, R::RDX, R::RBX, R::RSP, R::RBP, R::RSI, R::RDI,
    R::R8, R::R9, R::R10, R::R11, R::R12, R::R13, R::R14, R::R15,
];
const VECTORS: [R; 16] = [
    R::XMM0, R::XMM1, R::XMM2, R::XMM3, R::XMM4, R::XMM5, R::XMM6, R::XMM7,
    R::XMM8, R::XMM9, R::XMM10, R::XMM11, R::XMM12, R::XMM13, R::XMM14, R::XMM15,
];
/// Where EFLAGS holds CF, ZF, SF, OF and PF.
const FLAGS: [u32; 5] = [0, 6, 7, 11, 2];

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

/// What memory the code under test uses.
#[derive(Clone, Copy, PartialEq)]
enum Memory {
    None,
    /// RSP and RBP point into a stack frame with random contents.
    Stack,
    /// RBP points to the middle of `LENT_SIZE` bytes that were lent, and RCX is a small number.
    Lent,
}

fn emulator() -> Unicorn<'static, ()> {
    let mut uc = Unicorn::new(UcArch::X86, Mode::MODE_64).unwrap();
    uc.mem_map(CODE, 0x1000, Prot::ALL).unwrap();
    uc.mem_map(STACK, 0x10000, Prot::ALL).unwrap();
    uc.mem_map(LENT, 0x1000, Prot::ALL).unwrap();
    uc
}

/// Runs one instruction on both from random states. False if it isn't modelled, or the
/// model says that it goes outside of the memory that it may use.
fn compare(uc: &mut Unicorn<'static, ()>, rng: &mut Rng, code: &[u8], memory: Memory) -> bool {
    let (matched, faulted) = compare_with(uc, rng, code, memory, None, false);
    matched + faulted > 0
}

/// The need that an instruction raises #DE without.
fn fault(why: &str) -> Option<u64> {
    if why.contains("#DE") {
        Some(0)
    } else if why.contains("#GP") {
        Some(13)
    } else {
        None
    }
}

/// How many inputs raise #GP in both.
static GP_IN_BOTH: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// Like `compare`, but `set` may choose some of the registers, which leaves RCX unknown to
/// the model, and `rdx_zero` makes RDX a known 0. Counts the inputs on which both agree, and those on which the model says that
/// #DE is raised and QEMU raises an exception.
fn compare_with(
    uc: &mut Unicorn<'static, ()>,
    rng: &mut Rng,
    code: &[u8],
    memory: Memory,
    set: Option<&dyn Fn(&mut Rng, &mut [u64; 16])>,
    rdx_zero: bool,
) -> (u32, u32) {
    let mut entry = State::unknown(Arch::X86_64, "s");
    if rdx_zero {
        entry.regs[2] = E::konst(0, 64);
    }
    if memory == Memory::Lent {
        let start = entry.regs[5].sub(&E::konst(LENT_SIZE as u128 / 2, 64));
        entry.lent.regions = Rc::new(vec![Region { start, size: E::konst(LENT_SIZE as u128, 64), writable: true }]);
    }
    if memory == Memory::Stack {
        let sp = entry.regs[4].clone();
        entry.regs[4] = sp.sub(&E::konst(FRAME as u128, 64));
        entry.regs[5] = sp.sub(&E::konst(FRAME as u128 / 2, 64));
        for i in 0..KNOWN {
            entry.poke(i - KNOWN, &E::var(format!("m{i}"), 8));
        }
    }
    // Shifts by CL are only modelled if that is known.
    let known_count = (memory == Memory::None && set.is_none() && rng.next() & 1 == 0).then(|| rng.value());
    if let Some(count) = known_count {
        entry.regs[1] = E::konst(count as u128, 64);
    }
    let mut st = entry.clone();
    let Ok(next) = Arch::X86_64.step(&code.to_vec().into(), 0, &entry, &mut st) else { return (0, 0) };
    uc.mem_write(CODE, code).unwrap();
    uc.ctl_remove_cache(CODE, CODE + 0x1000).unwrap();
    let (mut matched, mut faulted) = (0, 0);
    for _ in 0..4 {
        let mut before: [u64; 16] = std::array::from_fn(|_| rng.value());
        before[1] = known_count.unwrap_or(before[1]);
        if let Some(set) = set {
            set(rng, &mut before);
        }
        if rdx_zero {
            before[2] = 0;
        }
        let flags = rng.next();
        let mut env = Env::new();
        let entry_rsp = if memory != Memory::None { TOP } else { before[4] };
        if memory == Memory::Lent {
            before[4] = TOP;
            before[5] = LENT + LENT_SIZE / 2;
            before[1] = (rng.next() % 17).wrapping_sub(8);
            let bytes: Vec<u8> = (0..LENT_SIZE).map(|_| rng.next() as u8).collect();
            uc.mem_write(LENT, &bytes).unwrap();
            env.extend(bytes.iter().enumerate().map(|(i, b)| (applied("mem", LENT as u128 + i as u128), *b as u128)));
        }
        if memory == Memory::Stack {
            before[4] = TOP - FRAME as u64;
            before[5] = TOP - FRAME as u64 / 2;
            let bytes: Vec<u8> = (0..KNOWN).map(|_| rng.next() as u8).collect();
            uc.mem_write(TOP - KNOWN as u64, &bytes).unwrap();
            env.extend(bytes.iter().enumerate().map(|(i, b)| (format!("m{i}"), *b as u128)));
        }
        let mut eflags = 2;
        for (i, r) in REGS.into_iter().enumerate() {
            uc.reg_write(r, before[i]).unwrap();
            env.insert(format!("s_r{i}"), before[i] as u128);
        }
        env.insert("s_r4".into(), entry_rsp as u128);
        for (i, r) in VECTORS.into_iter().enumerate() {
            let value = (rng.value() as u128) << 64 | rng.value() as u128;
            uc.reg_write_long(r, &value.to_le_bytes()).unwrap();
            env.insert(format!("s_v{i}"), value);
        }
        for (f, at) in FLAGS.into_iter().enumerate() {
            let value = flags >> f & 1;
            eflags |= value << at;
            env.insert(format!("s_f{f}"), value as u128);
        }
        uc.reg_write(R::EFLAGS, eflags).unwrap();
        let context = format!("{code:02x?} from {before:x?}, eflags {eflags:x}");
        let broken: Vec<_> = st.needs.iter().filter(|(ok, _)| ok.eval(&env) != Some(1)).collect();
        // The model lends less memory than QEMU maps, but a divide error has to be the same.
        let faults: Vec<Option<u64>> = broken.iter().map(|(_, why)| fault(why)).collect();
        // This QEMU does not check the alignment of SSE operands, which the CPU does: such
        // inputs are counted, and only the aligned ones are compared.
        if !faults.is_empty() && faults.iter().all(|f| *f == Some(13)) {
            GP_IN_BOTH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            continue;
        }
        if !faults.is_empty() && faults.iter().all(|f| f.is_some() && *f == faults[0]) {
            // Without a hook, QEMU goes on through a table of handlers that isn't there.
            let raised = Rc::new(Cell::new(None));
            let seen = raised.clone();
            let hook = uc
                .add_intr_hook(move |uc, vector| {
                    seen.set(Some(vector));
                    uc.emu_stop().unwrap();
                })
                .unwrap();
            // With a count of 1, QEMU stops before it takes the exception, so it runs to the
            // instruction after instead.
            let Next::Goto(after) = &next else { unreachable!("only DIV and aligned moves raise a fault") };
            let result = uc.emu_start(CODE, CODE + after, 0, 0);
            uc.remove_hook(hook).unwrap();
            let (rip, rax, rdx) = (uc.reg_read(R::RIP).unwrap(), uc.reg_read(R::RAX).unwrap(), uc.reg_read(R::RDX).unwrap());
            // QEMU keeps the exception that it never delivered, and makes the next one a
            // double fault, so it starts again.
            *uc = emulator();
            uc.mem_write(CODE, code).unwrap();
            assert_eq!(raised.get().map(u64::from), faults[0], "QEMU raises another exception or none on {context}, but the model does ({result:?}, then RIP {rip:#x}, RAX {rax:#x}, RDX {rdx:#x})");
            faulted += 1;
            if faults[0] == Some(13) {
                GP_IN_BOTH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            continue;
        }
        if !broken.is_empty() {
            continue;
        }
        matched += 1;
        let result = uc.emu_start(CODE, CODE + 0xfff, 0, 1);
        if let Next::Call { to, .. } = &next {
            // There is rarely any code there. What a call pushes is tested with whole programs.
            assert_eq!(to.eval(&env), Some(uc.reg_read(R::RIP).unwrap() as u128), "RIP after {context}");
            continue;
        }
        if let Err(e) = result {
            panic!("QEMU fails with {e:?} on {context}");
        }
        for (i, r) in REGS.into_iter().enumerate() {
            // The address of something outside the function has no known value.
            let is_global = st.regs[i].mentions(|name| name.contains("_global_"));
            let Some(model) = st.regs[i].eval(&env).map(|v| v as u64) else {
                assert!(is_global, "{r:?} is unknown after {context}");
                continue;
            };
            assert_eq!(model, uc.reg_read(r).unwrap(), "{r:?} after {context}");
        }
        for (i, r) in VECTORS.into_iter().enumerate() {
            let real = u128::from_le_bytes(uc.reg_read_long(r).unwrap()[..16].try_into().unwrap());
            assert_eq!(st.vectors[i].eval(&env), Some(real), "{r:?} after {context}");
        }
        let after = uc.reg_read(R::EFLAGS).unwrap();
        for (f, at) in FLAGS.into_iter().enumerate() {
            // No value means that the manual leaves the flag undefined.
            if let Some(model) = st.flags[f].eval(&env) {
                assert_eq!(model as u64, after >> at & 1, "flag {f} after {context}");
            }
        }
        if memory == Memory::Lent {
            for (i, real) in uc.mem_read_as_vec(LENT, LENT_SIZE as usize).unwrap().into_iter().enumerate() {
                let model = st.lent.byte(&E::konst(LENT as u128 + i as u128, 64)).eval(&env).unwrap();
                assert_eq!(model, real as u128, "lent memory at {i} after {context}");
            }
        }
        if memory == Memory::Stack {
            let real = uc.mem_read_as_vec(TOP - KNOWN as u64, KNOWN as usize).unwrap();
            for (i, real) in real.into_iter().enumerate() {
                let model = st.peek(i as i64 - KNOWN, 1).unwrap().eval(&env).unwrap();
                assert_eq!(model, real as u128, "memory at {i} after {context}");
            }
        }
        let to = match &next {
            Next::Goto(to) => *to,
            Next::Branch { cond, taken, otherwise } => {
                if cond.eval(&env) == Some(1) { *taken } else { *otherwise }
            }
            Next::Return { .. } | Next::Back { .. } | Next::Call { .. } => unreachable!("these are not generated"),
        };
        assert_eq!(CODE + to, uc.reg_read(R::RIP).unwrap(), "RIP after {context}");
    }
    (matched, faulted)
}

#[test]
fn instructions_match_qemu() {
    // Opcodes, and how many instructions at least have to be modelled. The bytes after are random.
    // Those that can have a memory operand are tried again with one that is on the stack.
    let mut classes: Vec<(String, Vec<Vec<u8>>, u32)> = vec![];
    let one = |ops: &[u8]| ops.iter().map(|&o| vec![o]).collect::<Vec<_>>();
    for (i, name) in ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"].iter().enumerate() {
        let forms: Vec<u8> = (0..6).map(|form| i as u8 * 8 + form).collect();
        classes.push((name.to_string(), one(&forms), 500));
    }
    classes.push(("arithmetic with an immediate".into(), one(&[0x80, 0x81, 0x83]), 500));
    classes.push(("test".into(), one(&[0x84, 0x85, 0xa8, 0xa9]), 500));
    classes.push(("mov".into(), one(&[0x88, 0x89, 0x8a, 0x8b, 0xb0, 0xb7, 0xb8, 0xbf]), 500));
    classes.push(("mov immediate".into(), one(&[0xc6, 0xc7]), 50));
    classes.push(("lea".into(), one(&[0x8d]), 500));
    classes.push(("movsxd".into(), one(&[0x63]), 300));
    classes.push(("shifts and rotates".into(), one(&[0xc1, 0xd1, 0xd3]), 200));
    classes.push(("not, neg, test".into(), one(&[0xf6, 0xf7]), 200));
    classes.push(("wide multiply".into(), one(&[0xf7]), 500));
    // Only the 64-bit form, with REX.W, is modelled.
    classes.push(("divide".into(), one(&[0xf7]), 500));
    classes.push(("inc, dec".into(), one(&[0xfe, 0xff]), 100));
    classes.push(("multiply by an immediate".into(), one(&[0x69, 0x6b]), 500));
    let two = |ops: Vec<u8>| ops.iter().map(|&o| vec![0x0f, o]).collect::<Vec<_>>();
    classes.push(("movzx, movsx".into(), two(vec![0xb6, 0xb7, 0xbe, 0xbf]), 500));
    classes.push(("cmov".into(), two((0x40..0x50).collect()), 500));
    classes.push(("setcc".into(), two((0x90..0xa0).collect()), 500));

    classes.push(("multiply".into(), two(vec![0xaf]), 500));

    // With the prefix that is a part of the opcode, or 0 if there is none.
    let simd = |prefix: u8, ops: &[u8]| ops.iter().map(|&o| vec![prefix, 0x0f, o]).collect::<Vec<_>>();
    classes.push(("simd moves".into(), [simd(0x66, &[0x6e, 0x7e, 0x6f, 0x7f, 0xd6]), simd(0xf3, &[0x6f, 0x7f, 0x7e])].concat(), 500));
    classes.push(("simd float moves".into(), simd(0, &[0x10, 0x11, 0x28, 0x29]), 500));
    // Only between registers.
    let lanes = [simd(0x66, &[0x70, 0xfc, 0xfd, 0xfe, 0xd4, 0xf8, 0xf9, 0xfa, 0xfb, 0xdb, 0xeb, 0xef, 0xdf]), simd(0, &[0x54, 0x56, 0x57])];
    let lanes = ("simd lanes and logic".to_string(), lanes.concat(), 500);

    let mut jobs: Vec<_> = classes.iter().cloned().map(|class| (class, Memory::None)).collect();
    for memory in [Memory::Stack, Memory::Lent] {
        jobs.extend(classes.iter().filter(|c| c.0 != "lea").cloned().map(|class| (class, memory)));
    }
    jobs.push((lanes, Memory::None));
    let stack = [0x50..=0x5f, 0x68..=0x68, 0x6a..=0x6a, 0xc9..=0xc9].into_iter().flatten().collect::<Vec<u8>>();
    jobs.push((("push, pop, leave".into(), one(&stack), 500), Memory::Stack));
    let check = &|seed: usize, (name, opcodes, least): (String, Vec<Vec<u8>>, u32), memory: Memory| {
        let mut uc = emulator();
        let mut rng = Rng(seed as u64 + 1);
        let mut modelled = 0;
        for _ in 0..4_000 {
            let r = rng.next();
            let mut code = vec![];
            let mut opcode = opcodes[(r >> 16) as usize % opcodes.len()].clone();
            if name.starts_with("simd") {
                code.extend(Some(opcode.remove(0)).filter(|p| *p != 0));
            } else if r & 7 == 0 {
                code.push(0x66);
            }
            if r & 0x18 != 0 {
                // REX.X and REX.B would change the base and index of a memory operand.
                let rex = (r >> 8) as u8 & if memory != Memory::None { 0xc } else { 0xf };
                code.push(0x40 | rex);
            }
            code.extend(opcode);
            // ModRM, mostly naming two registers, then room for SIB, displacement and immediate.
            let mut modrm = (r >> 32) as u8;
            if name == "wide multiply" {
                modrm = modrm & 0xc7 | 0x20;
            }
            if name == "divide" {
                modrm = modrm & 0xc7 | 0x30;
            }
            if name.starts_with("push") {
                // These have no ModRM.
            } else if memory == Memory::Lent {
                // [rbp + rcx * scale + displacement]
                code.extend([modrm & 0x38 | 0x44, (r >> 48) as u8 & 0xc0 | 0x0d]);
            } else if memory == Memory::Stack && r >> 40 & 1 == 0 {
                code.push(modrm & 0x38 | 0x45); // [rbp + displacement]
            } else if memory == Memory::Stack {
                code.extend([modrm & 0x38 | 0x44, 0x24]); // [rsp + displacement]
            } else {
                code.push(match name.as_str() {
                    "lea" => modrm,
                    // The others in this group are PUSH, which needs a stack, and branches.
                    "inc, dec" => modrm & 0x0f | 0xc0,
                    _ => modrm | 0xc0,
                });
            }
            code.extend(rng.next().to_le_bytes());
            code.extend(rng.next().to_le_bytes());
            code.truncate(15);
            modelled += compare(&mut uc, &mut rng, &code, memory) as u32;
        }
        let operand = ["", " on the stack", " in lent memory"][memory as usize];
        println!("{name}{operand}: {modelled} random instructions match");
        assert!(modelled >= least / 3, "{name}{operand}: only {modelled} were modelled");
    };
    std::thread::scope(|s| {
        for (seed, (class, memory)) in jobs.into_iter().enumerate() {
            s.spawn(move || check(seed, class, memory));
        }
    });
    println!("{} inputs raise #GP in the model, not compared", GP_IN_BOTH.load(std::sync::atomic::Ordering::Relaxed));
}

/// DIV r64 with dividends and divisors chosen to reach the edges: a high RDX, a divisor of 1,
/// the largest values, and the two ways to raise #DE, a divisor of 0 and a quotient that does
/// not fit. RDX is also tried as a known 0, which the model divides at 64 bits.
#[test]
fn divide_matches_qemu() {
    const RDX: usize = 2;
    let mut uc = emulator();
    let mut rng = Rng(7);
    // Whether each kind must fault, or must not, when the divisor is neither RAX nor RDX.
    let kinds: [(&str, Option<bool>, fn(&mut Rng, &mut [u64; 16], usize)); 8] = [
        ("high RDX", Some(false), |rng, r, d| {
            r[d] = rng.next() | 1 << 63;
            r[RDX] = r[d] - 1 - rng.next() % 3;
            r[0] = rng.next();
        }),
        ("divisor 1", Some(false), |rng, r, d| {
            r[d] = 1;
            r[RDX] = 0;
            r[0] = rng.value();
        }),
        ("largest", Some(false), |rng, r, d| {
            r[d] = u64::MAX;
            r[RDX] = u64::MAX - 1 - rng.next() % 2;
            r[0] = u64::MAX - rng.next() % 2;
        }),
        ("remainder 0", Some(false), |rng, r, d| {
            r[d] = rng.next() >> 32 | 2;
            let q = rng.next() >> 33;
            let n = q as u128 * r[d] as u128;
            (r[RDX], r[0]) = ((n >> 64) as u64, n as u64);
        }),
        ("divide by 0", Some(true), |rng, r, d| {
            r[d] = 0;
            r[RDX] = if rng.next() & 1 == 0 { 0 } else { rng.value() };
        }),
        ("quotient overflow", Some(true), |rng, r, d| {
            r[d] = rng.value() | 1;
            r[RDX] = r[d].saturating_add(rng.next() % 3);
        }),
        ("divisor 1, overflow", Some(true), |rng, r, d| {
            r[d] = 1;
            r[RDX] = 1 + rng.next() % 100;
        }),
        ("random", None, |_, _, _| {}),
    ];
    let mut totals = (0, 0);
    for (name, faults, kind) in kinds {
        let (mut matched, mut faulted) = (0, 0);
        for divisor in 0..16 {
            for rdx_zero in [false, true] {
                let code = [0x48 | (divisor >> 3) as u8, 0xf7, 0xf0 | (divisor & 7) as u8];
                let set = move |rng: &mut Rng, r: &mut [u64; 16]| kind(rng, r, divisor);
                for _ in 0..8 {
                    let (m, f) = compare_with(&mut uc, &mut rng, &code, Memory::None, Some(&set), rdx_zero);
                    assert_eq!(m + f, 4, "{name}: {code:02x?} is not modelled");
                    // RAX and RDX are both a part of the dividend, and RDX may be made 0.
                    if divisor != 0 && divisor != RDX && !(rdx_zero && faults == Some(true) && name != "divide by 0") {
                        match faults {
                            Some(true) => assert_eq!(f, 4, "{name}: {code:02x?} does not always fault"),
                            Some(false) => assert_eq!(m, 4, "{name}: {code:02x?} faults"),
                            None => {}
                        }
                    }
                    (matched, faulted) = (matched + m, faulted + f);
                }
            }
        }
        println!("divide, {name}: {matched} match, {faulted} raise #DE in both");
        totals = (totals.0 + matched, totals.1 + faulted);
    }
    assert!(totals.0 > 1000 && totals.1 > 1000, "{totals:?}");
}

#[test]
fn branches_match_qemu() {
    let mut uc = emulator();
    let mut rng = Rng(2);
    for cc in 0..16 {
        for _ in 0..50 {
            assert!(compare(&mut uc, &mut rng, &[0x70 | cc, 0x20], Memory::None));
            assert!(compare(&mut uc, &mut rng, &[0x0f, 0x80 | cc, 0x20, 0, 0, 0], Memory::None));
        }
    }
    assert!(compare(&mut uc, &mut rng, &[0xeb, 0x20], Memory::None));
    assert!(compare(&mut uc, &mut rng, &[0xe9, 0x20, 0, 0, 0], Memory::None));
}

/// Flips each bit of the subjects and of what they call. Where Rustle still finds the code
/// correct, QEMU has to agree.
fn accepted_corruptions_are_harmless(opt: Opt) {
    corrupt::sweep(Arch::X86_64, opt, THREADS, |seed| {
        let mut uc = emulator();
        uc.mem_map(PROGRAM, PROGRAM_SIZE, Prot::ALL).unwrap();
        let mut rng = Rng(seed);
        move |accepted: &Accepted| {
            let (spec, context) = (accepted.spec, &accepted.what);
            let memory = objfile::load(accepted.file, PROGRAM).unwrap();
            uc.mem_write(PROGRAM, &memory).unwrap();
            uc.ctl_remove_cache(PROGRAM, PROGRAM + PROGRAM_SIZE).unwrap();
            for round in 0..100 {
                let before: [u64; 16] = std::array::from_fn(|_| rng.value());
                REGS.into_iter().zip(before).for_each(|(r, v)| uc.reg_write(r, v).unwrap());
                let (mut random, mut free) = (Rng(rng.next()), LENT + 16);
                let mut place = |_, size| {
                    let at = free;
                    free = (at + size as u64 + 7) & !7;
                    at
                };
                let case =
                    Case::new(spec, round % 21, round % 3 == 0, &mut || random.next(), &mut || rng.value(), &mut place);
                let mut want = vec![0xa5; 512];
                uc.mem_write(LENT, &want).unwrap();
                for (_, at, before) in &case.memory {
                    uc.mem_write(*at, before).unwrap();
                }
                for (value, r) in case.regs.iter().zip(Arch::X86_64.arg_regs()) {
                    uc.reg_write(REGS[*r], *value).unwrap();
                }
                uc.mem_write(TOP, &DONE.to_le_bytes()).unwrap();
                uc.reg_write(R::RSP, TOP).unwrap();
                if let Err(e) = uc.emu_start(PROGRAM + accepted.address, DONE, 0, 1_000_000) {
                    panic!("QEMU fails with {e:?} on {context}");
                }
                assert_eq!(uc.reg_read(R::RIP).unwrap(), DONE, "{context}");
                assert_eq!(uc.reg_read(R::RSP).unwrap(), TOP + 8, "{context}");
                for r in Arch::X86_64.callee_saved().iter().filter(|r| **r != 4) {
                    assert_eq!(uc.reg_read(REGS[*r]).unwrap(), before[*r], "{:?} after {context}", REGS[*r]);
                }
                let result = (uc.reg_read(R::RAX).unwrap() as u128 & ((1 << spec.ret) - 1)) as u64;
                let got = uc.mem_read_as_vec(LENT, 512).unwrap();
                let mut after = vec![];
                for (_, at, before) in &case.memory {
                    let place = (at - LENT) as usize..(at - LENT) as usize + before.len();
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

/// MOVAPS and MOVDQA in memory need an address that is a multiple of 16, or the CPU raises #GP.
/// This QEMU does not check that, so the model is checked against the address itself.
#[test]
fn aligned_moves_need_alignment() {
    let mut rng = Rng(7);
    // Loads and stores of MOVAPS and MOVDQA at [rbp + 0x13].
    let codes: [&[u8]; 4] = [&[0x0f, 0x28, 0x45, 0x13], &[0x0f, 0x29, 0x4d, 0x13], &[0x66, 0x0f, 0x6f, 0x55, 0x13], &[0x66, 0x0f, 0x7f, 0x5d, 0x13]];
    for code in codes {
        let mut entry = State::unknown(Arch::X86_64, "s");
        let start = entry.regs[5].sub(&E::konst(LENT_SIZE as u128 / 2, 64));
        entry.lent.regions = Rc::new(vec![Region { start, size: E::konst(LENT_SIZE as u128, 64), writable: true }]);
        let mut st = entry.clone();
        Arch::X86_64.step(&code.to_vec().into(), 0, &entry, &mut st).unwrap();
        let gp: Vec<_> = st.needs.iter().filter(|(_, why)| why.contains("#GP")).collect();
        assert_eq!(gp.len(), 1, "{code:02x?} has no need for an aligned address");
        let (mut aligned, mut not) = (0, 0);
        for _ in 0..400 {
            let rbp = rng.next();
            let mut env = Env::new();
            for i in 0..16 {
                env.insert(format!("s_r{i}"), if i == 5 { rbp as u128 } else { rng.next() as u128 });
            }
            let ok = gp[0].0.eval(&env) == Some(1);
            assert_eq!(ok, rbp.wrapping_add(0x13) % 16 == 0, "{code:02x?} with RBP {rbp:#x}");
            if ok { aligned += 1 } else { not += 1 }
        }
        println!("{code:02x?}: {aligned} aligned, {not} raise #GP");
        assert!(aligned > 0 && not > 0);
    }
}
