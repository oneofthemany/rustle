//! Rustle has to say no to wrong code, and to code that it can't check.

use rustle::arch::Arch;
use rustle::build::{self, Opt};
use rustle::code::Code;
use rustle::objfile;
use rustle::specs::{SPECS, Spec};
use rustle::verify::{self, Verdict, meets_spec};
use std::process::Command;

fn spec(name: &str) -> &'static Spec {
    SPECS.iter().find(|s| s.name == name).unwrap()
}

fn arm(insns: &[u32]) -> Code {
    insns.iter().flat_map(|i| i.to_le_bytes()).collect::<Vec<u8>>().into()
}

fn x86(bytes: &[u8]) -> Code {
    bytes.to_vec().into()
}

fn agree(a: (Arch, &Code), b: (Arch, &Code), spec: &'static Spec) -> Verdict {
    verify::agree(a, b, spec).expect("neither has a loop")
}

fn refuted(v: Verdict) -> (Vec<u128>, String) {
    match v {
        Verdict::Refuted { args, why, .. } => (args, why),
        Verdict::Proven => panic!("wrongly proven"),
        Verdict::Rejected(why) => panic!("rejected: {why}"),
    }
}

fn rejected(v: Verdict) -> String {
    match v {
        Verdict::Rejected(why) => why,
        Verdict::Proven => panic!("wrongly proven"),
        Verdict::Refuted { why, .. } => panic!("refuted: {why}"),
    }
}

const RET: u32 = 0xd65f_03c0;

#[test]
fn wrong_condition_gives_a_real_counterexample() {
    // cmp w0, w1; csel w0, w0, w1, lt: the minimum.
    let code = arm(&[0x6b01_001f, 0x1a81_b000, RET]);
    let (args, _) = refuted(meets_spec(Arch::Aarch64, &code, spec("max_i32")));
    assert_ne!(args[0], args[1]);
}

#[test]
fn unsigned_compare_is_not_signed() {
    // cmp w0, w1; csel w0, w0, w1, hi, which differs only if the signs do.
    let code = arm(&[0x6b01_001f, 0x1a81_8000, RET]);
    let (args, _) = refuted(meets_spec(Arch::Aarch64, &code, spec("max_i32")));
    assert_ne!(args[0] >> 31, args[1] >> 31);
}

#[test]
fn upper_half_of_an_argument_is_garbage() {
    // cmp x0, #0; cneg x0, x0, mi: abs of 64 bits, used for 32.
    let code = arm(&[0xf100_001f, 0xda80_5400, RET]);
    assert!(matches!(meets_spec(Arch::Aarch64, &code, spec("abs_i64")), Verdict::Proven));
    refuted(meets_spec(Arch::Aarch64, &code, spec("abs_i32")));
}

#[test]
fn calling_convention_is_checked() {
    // A correct abs that first overwrites X19 with X0, and one that overwrites X30.
    let abs = [0xf100_001f, 0xda80_5400, RET];
    for clobber in [0xaa00_03f3, 0xaa00_03fe] {
        let code = arm(&[&[clobber], &abs[..]].concat());
        let (_, why) = refuted(meets_spec(Arch::Aarch64, &code, spec("abs_i64")));
        assert_eq!(why, "breaks the calling convention");
    }
    // mov rax, rdi; neg rax; cmovs rax, rdi; mov rbx, rdi; ret
    let code = [0x48, 0x89, 0xf8, 0x48, 0xf7, 0xd8, 0x48, 0x0f, 0x48, 0xc7, 0x48, 0x89, 0xfb, 0xc3];
    let (_, why) = refuted(meets_spec(Arch::X86_64, &x86(&code), spec("abs_i64")));
    assert_eq!(why, "breaks the calling convention");
}

#[test]
fn what_is_not_modelled_is_rejected() {
    let abs = spec("abs_i64");
    let cases: [(Arch, Code, &str); 8] = [
        (Arch::Aarch64, arm(&[0xf940_0000, RET]), "unsupported"), // ldr x0, [x0]
        (Arch::Aarch64, arm(&[0x1400_0000]), "loop"),             // b .
        (Arch::Aarch64, arm(&[0xd503_201f]), "no instruction"),   // nop, and off the end
        (Arch::X86_64, x86(&[0x48, 0x8b, 0x07, 0xc3]), "unsupported"), // mov rax, [rdi]
        // mov rax, -1 with REX.R, on which QEMU and the manual differ.
        (Arch::X86_64, x86(&[0x4c, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0xc3]), "unsupported"),
        // A return with a prefix that AMD and Intel take differently.
        (Arch::X86_64, x86(&[0x66, 0xc3]), "unsupported"),
        (Arch::X86_64, x86(&[0xeb, 0xfe]), "loop"),              // jmp .
        (Arch::X86_64, x86(&[0x90]), "no instruction"),             // nop, and off the end
    ];
    for (arch, code, why) in cases {
        let got = rejected(meets_spec(arch, &code, abs));
        assert!(got.contains(why), "{got}");
    }
}

/// The comparison between targets finds a wrong one without help from the spec.
#[test]
fn targets_that_differ_do_not_agree() {
    let s = spec("max_i32");
    let max = arm(&[0x6b01_001f, 0x1a81_c000, RET]);
    let min = arm(&[0x6b01_001f, 0x1a81_b000, RET]);
    let x86 = build::subjects_bytes(Arch::X86_64, Opt::O3).unwrap();
    let (x86, _) = objfile::function(&x86, "max_i32").unwrap();
    assert!(matches!(agree((Arch::Aarch64, &max), (Arch::X86_64, &x86), s), Verdict::Proven));
    refuted(agree((Arch::Aarch64, &min), (Arch::X86_64, &x86), s));
}

/// The command fails on a corrupted file, on both architectures.
#[test]
fn command_rejects_a_corrupted_binary() {
    // Which byte and bits turn "greater" into "less or equal": CSEL's condition, and CMOVG's opcode.
    for (arch, byte, flip) in [(Arch::Aarch64, 5, 0x10), (Arch::X86_64, 5, 0x01)] {
        let mut file = build::subjects_bytes(arch, Opt::O3).unwrap();
        let path = std::env::temp_dir().join(format!("rustle-{}-{}.o", arch.name(), std::process::id()));
        let run = |file: &[u8]| {
            std::fs::write(&path, file).unwrap();
            let out = Command::new(env!("CARGO_BIN_EXE_rustle")).arg("verify").arg(&path).output();
            let out = out.unwrap();
            (out.status.code(), String::from_utf8(out.stdout).unwrap())
        };
        let (status, text) = run(&file);
        assert_eq!(status, Some(0), "{text}");
        let (_, start) = objfile::function(&file, "max_i32").unwrap();
        file[start + byte] ^= flip;
        let (status, text) = run(&file);
        std::fs::remove_file(&path).unwrap();
        println!("{text}");
        assert_eq!(status, Some(1));
        assert!(text.contains("WRONG") && text.contains("32 of 33 proven"), "{text}");
    }
}

/// abs of 64 bits, on what is left in X0.
const ABS: [u32; 3] = [0xf100_001f, 0xda80_5400, RET];

fn arm_abs(before: &[u32]) -> Verdict {
    meets_spec(Arch::Aarch64, &arm(&[before, &ABS[..]].concat()), spec("abs_i64"))
}

/// The same for x86-64, on what is left in RDI.
fn x86_abs(before: &[u8]) -> Verdict {
    let abs = [0x48, 0x89, 0xf8, 0x48, 0xf7, 0xd8, 0x48, 0x0f, 0x48, 0xc7, 0xc3];
    meets_spec(Arch::X86_64, &x86(&[before, &abs[..]].concat()), spec("abs_i64"))
}

const PUSH_X0: u32 = 0xf81f_0fe0; // str x0, [sp, #-16]!
const POP_X0: u32 = 0xf841_07e0; // ldr x0, [sp], #16
const LOWER_SP: u32 = 0xd100_43ff; // sub sp, sp, #16
const RAISE_SP: u32 = 0x9100_43ff; // add sp, sp, #16

#[test]
fn correct_use_of_the_stack_is_proven() {
    assert!(matches!(arm_abs(&[PUSH_X0, POP_X0]), Verdict::Proven));
    assert!(matches!(x86_abs(&[0x57, 0x5f]), Verdict::Proven)); // push rdi; pop rdi
    // mov [rsp - 128], rdi; mov rdi, [rsp - 128]: the far end of the red zone.
    let red_zone = [0x48, 0x89, 0x7c, 0x24, 0x80, 0x48, 0x8b, 0x7c, 0x24, 0x80];
    assert!(matches!(x86_abs(&red_zone), Verdict::Proven));
}

#[test]
fn unprotected_memory_is_refuted() {
    // stur x0, [sp, #-8]; ldur x0, [sp, #-8]: aarch64 Linux has no red zone.
    let (_, why) = refuted(arm_abs(&[0xf81f_83e0, 0xf85f_83e0]));
    assert!(why.contains("below the stack pointer"), "{why}");
    // mov [rsp - 136], rdi: beyond the one that x86-64 has.
    let (_, why) = refuted(x86_abs(&[0x48, 0x89, 0xbc, 0x24, 0x78, 0xff, 0xff, 0xff]));
    assert!(why.contains("below the stack pointer"), "{why}");
}

#[test]
fn caller_frame_is_off_limits() {
    let (_, why) = refuted(arm_abs(&[0xf900_03e0])); // str x0, [sp]
    assert!(why.contains("writes its caller's"), "{why}");
    let (_, why) = refuted(x86_abs(&[0x48, 0x89, 0x3c, 0x24])); // mov [rsp], rdi: the return address
    assert!(why.contains("writes its caller's"), "{why}");
    let (_, why) = refuted(x86_abs(&[0x48, 0x8b, 0x44, 0x24, 0xfc])); // mov rax, [rsp - 4]: half of it
    assert!(why.contains("reads its caller's"), "{why}");
}

/// Popped data is gone even if the stack pointer moves back, since a signal may have come.
#[test]
fn popped_data_is_garbage() {
    refuted(arm_abs(&[PUSH_X0, RAISE_SP, LOWER_SP, POP_X0]));
    // On x86-64 the red zone keeps it: push rdi; pop rcx; sub rsp, 8; pop rdi.
    assert!(matches!(x86_abs(&[0x57, 0x59, 0x48, 0x83, 0xec, 8, 0x5f]), Verdict::Proven));
    // But not 136 bytes up: sub rsp, 136; push rdi; add rsp, 144; sub rsp, 144; pop rdi; add rsp, 136.
    let far = [
        0x48, 0x81, 0xec, 136, 0, 0, 0, 0x57, 0x48, 0x81, 0xc4, 144, 0, 0, 0, 0x48, 0x81, 0xec, 144, 0, 0, 0,
        0x5f, 0x48, 0x81, 0xc4, 136, 0, 0, 0,
    ];
    refuted(x86_abs(&far));
}

#[test]
fn uninitialized_memory_is_garbage() {
    refuted(arm_abs(&[LOWER_SP, POP_X0]));
    // It may be read if it doesn't matter: sub sp, sp, #16; ldr x1, [sp], #16.
    assert!(matches!(arm_abs(&[LOWER_SP, 0xf841_07e1]), Verdict::Proven));
}

#[test]
fn stack_pointer_is_checked() {
    let (_, why) = refuted(arm_abs(&[PUSH_X0]));
    assert_eq!(why, "breaks the calling convention");
    let (_, why) = refuted(x86_abs(&[0x57]));
    assert_eq!(why, "breaks the calling convention");
    // sub sp, sp, #8; str x0, [sp]
    let (_, why) = refuted(arm_abs(&[0xd100_23ff, 0xf900_03e0]));
    assert!(why.contains("aligned"), "{why}");
    // sub sp, sp, #2, lsl #12
    let why = rejected(arm_abs(&[0xd140_0bff]));
    assert!(why.contains("over 4096 bytes"), "{why}");
}

/// A fault counts only if some input reaches it, and then the counterexample is one that does.
#[test]
fn faults_depend_on_the_path() {
    // tbz x0, #63, +8; str x0, [sp]: only negative arguments store.
    let (args, why) = refuted(arm_abs(&[0xb6f8_0040, 0xf900_03e0]));
    assert!(args[0] >> 63 == 1 && why.contains("writes"), "{args:x?} {why}");
    // cmp x0, x0; b.eq +8; str x0, [sp]: never.
    assert!(matches!(arm_abs(&[0xeb00_001f, 0x5400_0040, 0xf900_03e0]), Verdict::Proven));
}

/// Two programs for one architecture must not be assumed to find the same garbage.
#[test]
fn garbage_is_not_shared_between_programs() {
    // A 64-bit abs used for 32 bits depends on the upper half of X0.
    let code = arm(&ABS);
    let wide = |s| agree((Arch::Aarch64, &code), (Arch::Aarch64, &code), s);
    assert!(matches!(wide(spec("abs_i64")), Verdict::Proven));
    refuted(wide(spec("abs_i32")));
}

// Slices and references. X0 and X1 are the address and length of the first slice.

fn compiled(arch: Arch, opt: Opt, name: &str) -> Code {
    objfile::function(&build::subjects_bytes(arch, opt).unwrap(), name).unwrap().0
}

/// `code` with instruction `at` replaced, which has to be `old`.
fn patched(code: &Code, at: usize, old: u32, new: u32) -> Code {
    let mut code = code.clone();
    let bytes = &mut code.bytes[at * 4..at * 4 + 4];
    assert_eq!(u32::from_le_bytes(bytes.try_into().unwrap()), old, "the compiler changed");
    bytes.copy_from_slice(&new.to_le_bytes());
    code
}

#[test]
fn out_of_bounds_access_is_refuted() {
    // ldr w0, [x0, x2, lsl #2]: no check at all.
    let (_, why) = refuted(meets_spec(Arch::Aarch64, &arm(&[0xb862_7800, RET]), spec("get_or")));
    assert!(why.contains("reads memory that it was not given"), "{why}");
    // mov eax, ecx; cmp rdx, rsi; ja +3; mov eax, [rdi + 4 * rdx]: off by one, `<=` for `<`.
    let off_by_one = [0x89, 0xc8, 0x48, 0x39, 0xf2, 0x77, 0x03, 0x8b, 0x04, 0x97, 0xc3];
    let (args, why) = refuted(meets_spec(Arch::X86_64, &x86(&off_by_one), spec("get_or")));
    assert!(why.contains("reads memory"), "{why} {args:x?}");
    // The same with `jae` is right.
    let mut right = off_by_one;
    right[5] = 0x73;
    assert!(matches!(meets_spec(Arch::X86_64, &x86(&right), spec("get_or")), Verdict::Proven));
}

/// An access that starts inside but ends outside, before a swap that is right.
#[test]
fn access_across_the_end_is_refuted() {
    let swap = [0xf940_0028, 0xf940_0009, 0xf900_0008, 0xf900_0029, RET];
    let with = |first: u32| meets_spec(Arch::Aarch64, &arm(&[&[first], &swap[..]].concat()), spec("swap_refs"));
    // ldur w10, [x0, #4] reads the last 4 of 8 bytes; ldur w10, [x0, #5] one more.
    assert!(matches!(with(0xb840_400a), Verdict::Proven));
    let (_, why) = refuted(with(0xb840_500a));
    assert!(why.contains("reads memory"), "{why}");
    // ldur w10, [x0, #-1]: and one before the start.
    let (_, why) = refuted(with(0xb85f_f00a));
    assert!(why.contains("reads memory"), "{why}");
}

#[test]
fn shared_references_are_read_only() {
    // cmp x2, x1; b.hs +12; ldr w3, [x0, x2, lsl #2]; str w3, [x0, x2, lsl #2]; mov w0, w3; ret:
    // it writes back what is there already.
    let code = arm(&[0xeb01_005f, 0x5400_0062, 0xb862_7803, 0xb822_7803, 0x2a03_03e0, RET]);
    let (_, why) = refuted(meets_spec(Arch::Aarch64, &code, spec("get_or")));
    assert!(why.contains("writes memory that it was not given"), "{why}");
}

#[test]
fn wrong_memory_is_refuted() {
    // ldr x8, [x1]; str x8, [x0]; ret: only half of a swap.
    let (_, why) = refuted(meets_spec(Arch::Aarch64, &arm(&[0xf940_0028, 0xf900_0008, RET]), spec("swap_refs")));
    assert!(why.contains("of argument 1"), "{why}");
    // ret: nothing at all.
    refuted(meets_spec(Arch::Aarch64, &arm(&[RET]), spec("swap_refs")));
    // The comparison of two programs sees it without the spec.
    let right = compiled(Arch::X86_64, Opt::O3, "swap_refs");
    let half = arm(&[0xf940_0028, 0xf900_0008, RET]);
    let (_, why) = refuted(agree((Arch::Aarch64, &half), (Arch::X86_64, &right), spec("swap_refs")));
    assert!(why.contains("of argument 1"), "{why}");
}

/// A panic is a fault, but only if an input gets there.
#[test]
fn reachable_panics_are_refuted() {
    let good = compiled(Arch::Aarch64, Opt::O0, "get_or");
    assert!(good.links.values().any(|link| link.name.contains("panic")));
    // cmp x2, x1; b.lo +8; bl panic; then as if it can't be out of bounds.
    let mut code = arm(&[0xeb01_005f, 0x5400_0043, 0x9400_0000, 0xb862_7800, RET]);
    let why = rejected(meets_spec(Arch::Aarch64, &code, spec("get_or")));
    assert!(why.contains("calls an unknown function"), "{why}");
    code.links.insert(8, "core::panicking::panic_bounds_check".into());
    let (_, why) = refuted(meets_spec(Arch::Aarch64, &code, spec("get_or")));
    assert!(why.contains("panics"), "{why}");
    code.links.insert(8, "memcpy".into());
    let why = rejected(meets_spec(Arch::Aarch64, &code, spec("get_or")));
    assert!(why.contains("calls memcpy"), "{why}");
}

// Loops. This is `sum`, which adds up W8, with X0 as a cursor and X1 as what is left.
const SUM: [u32; 8] = [
    0x2a1f_03e8, // mov w8, wzr
    0xb400_00a1, // cbz x1, end
    0xb840_4409, // loop: ldr w9, [x0], #4
    0xf100_0421, // subs x1, x1, #1
    0x0b08_0128, // add w8, w9, w8
    0x54ff_ffa1, // b.ne loop
    0x2a08_03e0, // end: mov w0, w8
    RET,
];

fn sum_with(at: usize, new: u32) -> Verdict {
    let mut code = SUM;
    code[at] = new;
    meets_spec(Arch::Aarch64, &arm(&code), spec("sum"))
}

#[test]
fn wrong_loops_are_refuted() {
    assert!(matches!(sum_with(7, RET), Verdict::Proven));
    // It starts from whatever is in W8: mov w8, w8.
    refuted(sum_with(0, 0x2a08_03e8));
    // It enters the loop when there is nothing: nop.
    let (_, why) = refuted(sum_with(1, 0xd503_201f));
    assert!(why.contains("reads memory"), "{why}");
    // It reads the same element again: ldr w9, [x0].
    refuted(sum_with(2, 0xb940_0009));
    // It counts by two: subs x1, x1, #2. An odd length never gets to zero.
    let (_, why) = refuted(sum_with(3, 0xf100_0821));
    assert!(why.contains("reads memory") || why.contains("returns"), "{why}");
    // It subtracts: sub w8, w8, w9.
    refuted(sum_with(4, 0x4b09_0108));
    // It goes around once: nop.
    refuted(sum_with(5, 0xd503_201f));
}

/// These are right for every length that could be tried, so only a proof can tell.
#[test]
fn loops_that_fail_only_for_huge_lengths_are_not_proven() {
    // subs w1, w1, #1 counts in 32 bits, which is wrong from 2^32 elements on.
    let why = rejected(sum_with(3, 0x7100_0421));
    println!("{why}");
    // cbz w1, end: 2^32 elements look like none.
    let why = rejected(sum_with(1, 0x3400_00a1));
    println!("{why}");
}

/// A loop has to end. Here `position` stays where it is once it finds `x`.
#[test]
fn endless_loops_are_not_proven() {
    let code = compiled(Arch::Aarch64, Opt::O3, "position");
    assert!(matches!(meets_spec(Arch::Aarch64, &code, spec("position")), Verdict::Proven));
    let at = code.bytes.chunks(4).position(|i| i[3] == 0x54 && i[0] & 0xf == 0).expect("b.eq");
    let old = u32::from_le_bytes(code.bytes[at * 4..at * 4 + 4].try_into().unwrap());
    // b.eq to itself.
    let why = rejected(meets_spec(Arch::Aarch64, &patched(&code, at, old, 0x5400_0000), spec("position")));
    println!("{why}");
}

/// The same for one value that no sample has, and with everything else right.
#[test]
fn loops_that_hang_on_one_value_are_not_proven() {
    let mut code = [
        0x2a1f_03e8, // mov w8, wzr
        0xb400_0101, // cbz x1, end
        0xb940_0009, // loop: ldr w9, [x0]
        0x716a_f13f, // cmp w9, #0xabc000
        0x54ff_ffc0, // b.eq loop
        0x9100_1000, // add x0, x0, #4
        0xf100_0421, // subs x1, x1, #1
        0x0b08_0128, // add w8, w9, w8
        0x54ff_ff41, // b.ne loop
        0x2a08_03e0, // end: mov w0, w8
        RET,
    ];
    let why = rejected(meets_spec(Arch::Aarch64, &arm(&code), spec("sum")));
    assert!(why.contains("found no proof"), "{why}");
    code[4] = 0xd503_201f; // nop
    assert!(matches!(meets_spec(Arch::Aarch64, &arm(&code), spec("sum")), Verdict::Proven));
}

/// An error in the main part of an unrolled loop, which short slices never reach.
#[test]
fn unrolled_loops_are_checked() {
    let good = compiled(Arch::X86_64, Opt::O3Scalar, "add_to_all");
    // add dword ptr [rdi + 4*rcx + 8], edx
    let add = [0x01, 0x54, 0x8f, 0x08];
    let at = good.bytes.windows(4).position(|w| w == add).expect("the loop is unrolled by 4");
    let mut code = good.clone();
    code.bytes[at + 3] = 0x04;
    let (_, why) = refuted(meets_spec(Arch::X86_64, &code, spec("add_to_all")));
    assert!(why.contains("of argument 0"), "{why}");
}

/// Changes to the loop's result that a sample is unlikely to show.
#[test]
fn a_loop_that_is_wrong_for_one_value_is_refuted() {
    // hash: a cursor in X8, and X0 = value ^ ror(X0, 59). Skip the update for the byte 0x5a.
    let code = arm(&[
        0xaa00_03e8, 0xd284_64a0, 0xf2b0_8440, 0xf2d3_9c80, 0xf2f9_7e40, // x8 = x0; x0 = the start
        0xb400_00e1, // cbz x1, end
        0x3840_1509, // loop: ldrb w9, [x8], #1
        0xf100_0421, // subs x1, x1, #1
        0xcac0_ed2a, // eor x10, x9, x0, ror #59
        0x1a9f_17eb, // cset w11, eq
        0xaa0a_03e0, // mov x0, x10
        0x54ff_ff61, // b.ne loop
        RET,
    ]);
    assert!(matches!(meets_spec(Arch::Aarch64, &code, spec("hash")), Verdict::Proven));
    let mut wrong = code.clone();
    // cset becomes: cmp w9, #0x5a. mov becomes: csel x0, x0, x10, eq. The branch becomes: cbnz x1.
    for (at, insn) in [(9, 0x7101_693fu32), (10, 0x9a8a_0000), (11, 0xb5ff_ff61)] {
        wrong.bytes[at * 4..at * 4 + 4].copy_from_slice(&insn.to_le_bytes());
    }
    let (_, why) = refuted(meets_spec(Arch::Aarch64, &wrong, spec("hash")));
    assert!(why.contains("returns"), "{why}");
}

// SIMD code, as the compiler makes it.

/// The only place where `code` has the instruction.
fn place(code: &Code, insn: u32) -> usize {
    let all: Vec<usize> = (0..code.bytes.len() / 4).filter(|i| code.bytes[i * 4..i * 4 + 4] == insn.to_le_bytes()).collect();
    assert_eq!(all.len(), 1, "the compiler changed: {insn:08x} is at {all:?}");
    all[0]
}

fn simd_sum_with(old: u32, new: u32) -> Verdict {
    let code = compiled(Arch::Aarch64, Opt::O3, "sum");
    meets_spec(Arch::Aarch64, &patched(&code, place(&code, old), old, new), spec("sum"))
}

const NOP: u32 = 0xd503_201f;
/// mov v0.s[0], w8, which starts the second loop with the sum so far in one lane.
const FIRST_LANE: u32 = 0x4e04_1d00;

#[test]
fn it_does_not_matter_which_lane_has_which_part() {
    // mov v0.s[1], w8
    assert!(matches!(simd_sum_with(FIRST_LANE, 0x4e0c_1d00), Verdict::Proven));
}

#[test]
fn wrong_lanes_are_refuted() {
    // The sum so far is lost, or is in two lanes: nop, and dup v0.4s, w8.
    refuted(simd_sum_with(FIRST_LANE, NOP));
    refuted(simd_sum_with(FIRST_LANE, 0x4e04_0d00));
    // add v3.4s, v7.4s, v3.4s: a quarter of the elements is lost.
    refuted(simd_sum_with(0x4ea3_84e3, NOP));
    // add v0.4s, v3.4s, v0.4s: the same after the loop.
    refuted(simd_sum_with(0x4ea0_8460, NOP));
}

/// Two lanes of 64 bits instead of four of 32 differ only if there is a carry.
#[test]
fn wrong_lane_width_is_not_proven() {
    assert!(!matches!(simd_sum_with(0x4ea3_84e3, 0x4ee3_84e3), Verdict::Proven));
}

#[test]
fn wrong_simd_writes_are_refuted() {
    let good = compiled(Arch::X86_64, Opt::O3, "add_to_all");
    // pshufd xmm0, xmm0, 0, which copies `x` to all lanes. With 1, three get a zero.
    let shuffle = [0x66, 0x0f, 0x70, 0xc0, 0x00];
    let at = good.bytes.windows(5).position(|w| w == shuffle).expect("the compiler changed");
    let mut code = good.clone();
    code.bytes[at + 4] = 1;
    let (_, why) = refuted(meets_spec(Arch::X86_64, &code, spec("add_to_all")));
    assert!(why.contains("of argument 0"), "{why}");
}

/// Lanes that add up in every sample, but not for one value. The loop ends before it does
/// anything, so only the proof that the lanes still add up can see it.
#[test]
fn lanes_that_are_wrong_for_one_value_are_refuted() {
    let mut code = [
        0x6f00_e400, // movi v0.2d, #0
        0xb400_0101, // loop: cbz x1, end
        0xb840_4409, // ldr w9, [x0], #4
        0x716a_f13f, // cmp w9, #0xabc000
        0x1a89_03e9, // csel w9, wzr, w9, eq
        0x1e27_0121, // fmov s1, w9
        0xf100_0421, // subs x1, x1, #1
        0x4ea0_8420, // add v0.4s, v1.4s, v0.4s
        0x17ff_fff9, // b loop
        0x4eb1_b800, // end: addv s0, v0.4s
        0x1e26_0000, // fmov w0, s0
        RET,
    ];
    refuted(meets_spec(Arch::Aarch64, &arm(&code), spec("sum")));
    code[4] = NOP;
    assert!(matches!(meets_spec(Arch::Aarch64, &arm(&code), spec("sum")), Verdict::Proven));
}

/// The function `name` in an object file made from assembly, where each function is a label
/// and its instructions.
fn assembled(arch: Arch, name: &str, functions: &[(&str, &str)], rest: &str) -> Code {
    let function = |(name, body): &(&str, &str)| {
        format!(".globl {name}\n.type {name}, %function\n{name}:\n{body}\n.size {name}, . - {name}\n")
    };
    let text: String = functions.iter().map(function).collect();
    let file = build::assemble(arch, &format!(".text\n{text}\n{rest}\n")).unwrap();
    objfile::function(&file, name).unwrap().0
}

/// An abs of 64 bits made of these functions, the first of which is the one under test.
fn arm_calls(functions: &[(&str, &str)], rest: &str) -> Verdict {
    meets_spec(Arch::Aarch64, &assembled(Arch::Aarch64, "abs_i64", functions, rest), spec("abs_i64"))
}
fn x86_calls(functions: &[(&str, &str)], rest: &str) -> Verdict {
    meets_spec(Arch::X86_64, &assembled(Arch::X86_64, "abs_i64", functions, rest), spec("abs_i64"))
}

const ARM_CALLER: (&str, &str) = ("abs_i64", "stp x29, x30, [sp, #-16]!; bl helper; ldp x29, x30, [sp], #16; ret");
const X86_CALLER: (&str, &str) = ("abs_i64", "push rbp; call helper; pop rbp; ret");
const ARM_ABS: &str = "cmp x0, #0; cneg x0, x0, mi; ret";
const X86_ABS: &str = "mov rax, rdi; neg rax; cmovs rax, rdi; ret";

fn not_proven(v: Verdict) {
    assert!(!matches!(v, Verdict::Proven), "wrongly proven");
}
fn proven(v: Verdict) {
    match v {
        Verdict::Proven => {}
        Verdict::Refuted { why, .. } | Verdict::Rejected(why) => panic!("not proven: {why}"),
    }
}

#[test]
fn calls_are_followed() {
    proven(arm_calls(&[ARM_CALLER, ("helper", ARM_ABS)], ""));
    proven(x86_calls(&[X86_CALLER, ("helper", X86_ABS)], ""));
    // Tail calls.
    proven(arm_calls(&[("abs_i64", "b helper"), ("helper", ARM_ABS)], ""));
    proven(x86_calls(&[("abs_i64", "jmp helper"), ("helper", X86_ABS)], ""));
    // Through a register, and through the global offset table.
    proven(x86_calls(&[("abs_i64", "push rbp; lea rax, [rip + helper]; call rax; pop rbp; ret"), ("helper", X86_ABS)], ""));
    proven(x86_calls(&[("abs_i64", "push rbp; call [rip + helper@GOTPCREL]; pop rbp; ret"), ("helper", X86_ABS)], ""));
    // Twice, which has to return to a different place each time.
    let twice = "stp x29, x30, [sp, #-16]!; bl helper; bl helper; ldp x29, x30, [sp], #16; ret";
    proven(arm_calls(&[("abs_i64", twice), ("helper", ARM_ABS)], ""));
}

#[test]
fn wrong_callees_are_refuted() {
    for (caller, abs) in [(ARM_CALLER, "cmp x0, #0; cneg x0, x0, gt; ret"), (("abs_i64", "b helper"), "ret")] {
        refuted(arm_calls(&[caller, ("helper", abs)], ""));
    }
    refuted(x86_calls(&[X86_CALLER, ("helper", "mov rax, rdi; neg rax; cmovns rax, rdi; ret")], ""));
}

#[test]
fn callees_have_to_follow_the_calling_convention_where_it_matters() {
    let (_, why) = refuted(arm_calls(&[ARM_CALLER, ("helper", &format!("mov x19, x0; {ARM_ABS}"))], ""));
    assert_eq!(why, "breaks the calling convention");
    let (_, why) = refuted(x86_calls(&[X86_CALLER, ("helper", &format!("mov rbx, rdi; {X86_ABS}"))], ""));
    assert_eq!(why, "breaks the calling convention");
    // What a call overwrites is gone: X30, unless the caller saves it.
    let (_, why) = refuted(arm_calls(&[("abs_i64", "bl helper; ret"), ("helper", ARM_ABS)], ""));
    assert_eq!(why, "breaks the calling convention");
    // On x86-64, the red zone.
    let red = "mov [rsp - 8], rdi; call helper; mov rdi, [rsp - 8]; mov rax, rdi; neg rax; cmovs rax, rdi; ret";
    not_proven(x86_calls(&[("abs_i64", red), ("helper", "ret")], ""));
    // A tail call with a frame still there.
    not_proven(arm_calls(&[("abs_i64", "sub sp, sp, #16; b helper"), ("helper", ARM_ABS)], ""));
    not_proven(x86_calls(&[("abs_i64", "push rbp; jmp helper"), ("helper", X86_ABS)], ""));
}

#[test]
fn callees_have_to_return_to_their_caller() {
    let wrong = "does not return to where it was called";
    let got = rejected(arm_calls(&[ARM_CALLER, ("helper", &format!("add x30, x30, #4; {ARM_ABS}"))], ""));
    assert!(got.contains(wrong), "{got}");
    let got = rejected(x86_calls(&[X86_CALLER, ("helper", &format!("add qword ptr [rsp], 1; {X86_ABS}"))], ""));
    assert!(got.contains(wrong), "{got}");
    let got = rejected(x86_calls(&[X86_CALLER, ("helper", &format!("push rdi; {X86_ABS}"))], ""));
    assert!(got.contains(wrong), "{got}");
    // With the stack pointer not as it was.
    not_proven(arm_calls(&[ARM_CALLER, ("helper", &format!("sub sp, sp, #16; {ARM_ABS}"))], ""));
}

#[test]
fn calls_that_cannot_be_followed_are_rejected() {
    let got = rejected(arm_calls(&[ARM_CALLER], ""));
    assert!(got.contains("calls helper"), "{got}");
    let got = rejected(x86_calls(&[X86_CALLER], ""));
    assert!(got.contains("calls helper"), "{got}");
    let got = rejected(x86_calls(&[("abs_i64", "push rbp; call rdi; pop rbp; ret")], ""));
    assert!(got.contains("calls an unknown function"), "{got}");
    // Recursion, which may never end.
    let got = rejected(arm_calls(&[ARM_CALLER, ("helper", ARM_CALLER.1)], ""));
    assert!(got.contains("recursive"), "{got}");
    let got = rejected(x86_calls(&[X86_CALLER, ("helper", X86_CALLER.1)], ""));
    assert!(got.contains("recursive"), "{got}");
    // Into the middle of a function.
    not_proven(arm_calls(&[("abs_i64", "b helper + 4"), ("helper", &format!("nop; {ARM_ABS}"))], ""));
}

#[test]
fn panics_in_callees_are_refuted() {
    let panics = "cbz x0, 1f; cmp x0, #0; cneg x0, x0, mi; ret; 1: bl _ZN4core9panicking5panic17h0E";
    let (args, why) = refuted(arm_calls(&[ARM_CALLER, ("helper", panics)], ""));
    assert_eq!(args, [0]);
    assert!(why.contains("panics") && why.contains("in helper"), "{why}");
}

/// What memory a global has is known only if nothing can write to it.
#[test]
fn only_constants_are_read() {
    let data = |section: &str, value: u64| format!(".section {section}\n.balign 8\nother: .quad 0\ndata: .quad {value}\n");
    let arm = "adrp x8, data; ldr x8, [x8, :lo12:data]; add x0, x0, x8; cmp x0, #0; cneg x0, x0, mi; ret";
    let x86 = "add rdi, [rip + data]; mov rax, rdi; neg rax; cmovs rax, rdi; ret";
    proven(arm_calls(&[("abs_i64", arm)], &data(".rodata", 0)));
    proven(x86_calls(&[("abs_i64", x86)], &data(".rodata", 0)));
    refuted(arm_calls(&[("abs_i64", arm)], &data(".rodata", 1)));
    refuted(x86_calls(&[("abs_i64", x86)], &data(".rodata", 1)));
    for v in [arm_calls(&[("abs_i64", arm)], &data(".data", 0)), x86_calls(&[("abs_i64", x86)], &data(".data", 0))] {
        let got = rejected(v);
        assert!(got.contains("global"), "{got}");
    }
    // The halves of two addresses.
    let mixed = arm.replace(":lo12:data", ":lo12:other");
    rejected(arm_calls(&[("abs_i64", &mixed)], &data(".rodata", 0)));
    // One that the linker has yet to fill in.
    let address = ".section .rodata\n.balign 8\ndata: .quad abs_i64\n";
    rejected(arm_calls(&[("abs_i64", arm)], address));
}

/// Branches that leave a function without a call, also backwards.
#[test]
fn branches_out_of_a_callee_are_rejected() {
    let first = ("abs_i64", "stp x29, x30, [sp, #-16]!; bl second; ldp x29, x30, [sp], #16; ret");
    for branch in ["cbz x0, helper", "b.eq helper + 4", "tbz x0, #0, after"] {
        let second = format!("cmp x0, #0; {branch}; cneg x0, x0, mi; ret");
        let all = [first, ("helper", ARM_ABS), ("second", &second), ("after", ARM_ABS)];
        let code = assembled(Arch::Aarch64, "abs_i64", &all, "");
        let got = rejected(meets_spec(Arch::Aarch64, &code, spec("abs_i64")));
        assert!(got.contains("in second"), "{got}");
    }
}

/// Proves the function made of `body`, then makes each change to it, which breaks it: what to
/// replace, by what, and whether a small input shows that it is wrong. If not, it is enough
/// that there is no proof.
fn each_change_is_noticed(arch: Arch, name: &str, body: &str, changes: &[(&str, &str, bool)]) {
    let verdict = |body: &str| meets_spec(arch, &assembled(arch, name, &[(name, body)], ""), spec(name));
    proven(verdict(body));
    std::thread::scope(|s| {
        for (old, new, is_small) in changes {
            let verdict = &verdict;
            s.spawn(move || {
                assert_eq!(body.matches(old).count(), 1, "{old} is not there once");
                match (verdict(&body.replace(old, new)), is_small) {
                    (Verdict::Refuted { .. }, _) => {}
                    (Verdict::Rejected(why), false) => println!("{name} with {new} for {old}: {why}"),
                    (Verdict::Proven, _) => panic!("{name} with {new} for {old} is wrongly proven"),
                    (Verdict::Rejected(why), true) => panic!("{name} with {new} for {old} is only rejected: {why}"),
                }
            });
        }
    });
}

#[test]
fn wrong_sorts_are_not_proven() {
    let arm = "cmp x1, #2; b.lo 9f; mov x2, #1
        2: ldr w3, [x0, x2, lsl #2]; mov x4, x2
        3: sub x5, x4, #1; ldr w6, [x0, x5, lsl #2]; cmp w6, w3; b.ls 4f
        str w6, [x0, x4, lsl #2]; mov x4, x5; cbnz x4, 3b
        4: str w3, [x0, x4, lsl #2]; add x2, x2, #1; cmp x2, x1; b.ne 2b
        9: ret";
    each_change_is_noticed(Arch::Aarch64, "insertion_sort", arm, &[
        // The other way around, and as signed numbers.
        ("b.ls 4f", "b.hs 4f", true),
        ("b.ls 4f", "b.le 4f", false),
        // Some elements are never looked at.
        ("mov x2, #1", "mov x2, #2", false),
        ("cmp x1, #2", "cmp x1, #3", true),
        // Elements get lost, or are there twice.
        ("str w3, [x0, x4, lsl #2]", "nop", true),
        ("str w3, [x0, x4, lsl #2]", "str w6, [x0, x4, lsl #2]", true),
        ("str w6, [x0, x4, lsl #2]", "str wzr, [x0, x4, lsl #2]", true),
        ("mov x4, x2", "str wzr, [x0, x2, lsl #2]; mov w3, wzr; mov x4, x2", true),
        // It writes what an element holds, but one byte after it. This is at the end, since
        // sorting would go wrong after it.
        ("b.ne 2b", "b.ne 2b; ldr w9, [x0]; stur w9, [x0, #1]", false),
        // It changes a register that belongs to the caller.
        ("mov x2, #1", "mov x2, #1; mov x19, #0", true),
        // Accesses before the start and after the end.
        ("cbnz x4, 3b", "b 3b", true),
        ("cmp x2, x1; b.ne 2b", "cmp x2, x1; b.ls 2b", true),
        // It never ends: the outer loop, the inner one, or only for one value.
        ("add x2, x2, #1", "nop", false),
        ("mov x4, x5; cbnz", "cbnz", false),
        ("mov x4, x2", "mov x4, x2; movz w7, #0x1234, lsl #16; 8: cmp w3, w7; b.eq 8b", false),
        // It is wrong only for one value, or for more elements than any test has.
        ("mov x4, x2", "mov x4, x2; movz w7, #0x1234, lsl #16; cmp w3, w7; cinc w3, w3, eq", false),
        ("cmp x2, x1; b.ne", "cmp w2, w1; b.ne", false),
        // For one value, it forgets the length, and stops early.
        ("mov x4, x2", "mov x4, x2; movz w7, #0x1234, lsl #16; cmp w3, w7; csinc x1, x1, x2, ne", false),
    ]);
    let x86 = "cmp rsi, 2; jb 9f; mov ecx, 1
        2: mov eax, dword ptr [rdi + 4*rcx]; mov rdx, rcx
        3: mov r8d, dword ptr [rdi + 4*rdx - 4]; cmp r8d, eax; jbe 4f
        mov dword ptr [rdi + 4*rdx], r8d; dec rdx; jne 3b
        4: mov dword ptr [rdi + 4*rdx], eax; inc rcx; cmp rcx, rsi; jne 2b
        9: ret";
    each_change_is_noticed(Arch::X86_64, "insertion_sort", x86, &[
        ("jbe 4f", "jae 4f", true),
        ("jbe 4f", "jle 4f", false),
        ("mov ecx, 1", "mov ecx, 2", false),
        ("mov dword ptr [rdi + 4*rdx], eax", "nop", true),
        ("mov dword ptr [rdi + 4*rdx], r8d", "mov dword ptr [rdi + 4*rdx], eax", true),
        ("dec rdx; jne 3b", "dec rdx; jmp 3b", true),
        ("inc rcx", "nop", false),
        ("cmp rcx, rsi", "cmp ecx, esi", false),
    ]);
}

/// Makes each change to the source of a sort, which breaks it: what to replace, by what, and
/// whether a short slice shows that it is wrong. That has to be found before any proof is tried,
/// since that takes long. If not, it is enough that there is no proof.
fn each_source_change_is_noticed(name: &str, changes: &[(&str, &str, bool)]) {
    std::thread::scope(|s| {
        for arch in Arch::ALL {
            // One at a time: a search that runs out of time would go on to the proof.
            s.spawn(move || {
                for (old, new, is_small) in changes {
                    assert_eq!(build::SUBJECTS.matches(old).count(), 1, "{old} is not there once");
                    let file = build::compile(arch, Opt::O3, &build::SUBJECTS.replace(old, new)).unwrap();
                    let (code, _) = objfile::function(&file, name).unwrap();
                    match meets_spec(arch, &code, spec(name)) {
                        Verdict::Refuted { .. } => {}
                        Verdict::Rejected(why) if !is_small => println!("{name} with {new} for {old}: {why}"),
                        Verdict::Rejected(why) => panic!("{name} with {new} for {old} is only rejected: {why}"),
                        Verdict::Proven => panic!("{name} with {new} for {old} is wrongly proven"),
                    }
                }
            });
        }
    });
}

#[test]
fn wrong_quicksorts_are_not_proven() {
    each_source_change_is_noticed("quicksort", &[
        // The pivot stays at the end.
        ("    v.swap(store, last);\n    store\n", "    store\n", true),
        // The other way around, and as signed numbers.
        ("if v[i] < pivot {", "if v[i] > pivot {", true),
        ("if v[i] < pivot {", "if (v[i] as i32) < pivot as i32 {", true),
        // One element is never looked at, or two are left as they are.
        ("for i in 0..last {", "for i in 1..last {", true),
        ("while v.len() > 1 {\n        let middle", "while v.len() > 2 {\n        let middle", true),
        // An element is lost, and another there twice.
        ("v.swap(i, store);\n            store += 1;", "v[store] = v[i];\n            store += 1;", true),
        // It is wrong only for one value.
        ("if v[i] < pivot {", "if v[i] < pivot && v[i] != 0x1234_0000 {", true),
        // The pivot is in the right part again, so that may never get shorter.
        ("        let right = &mut right[1..];\n", "", false),
        // It calls itself with the same slice, for one length that no short slice has.
        ("while v.len() > 1 {\n        let middle", "if v.len() == 1000 {\n        quicksort(v);\n    }\n    while v.len() > 1 {\n        let middle", false),
    ]);
}

#[test]
fn wrong_heapsorts_are_not_proven() {
    each_source_change_is_noticed("heapsort", &[
        // The children are one too low, or one too high. The first has too many paths to find a slice.
        ("2 * node + 1", "2 * node", false),
        ("2 * node + 1", "2 * node + 2", true),
        // Parents are repaired before their children, or the first one isn't.
        ("(0..len / 2).rev()", "0..len / 2", true),
        ("(0..len / 2).rev()", "(1..len / 2).rev()", true),
        // The smaller child, or the second one is forgotten when it is the last, or it may be after the end.
        ("v[child] < v[child + 1]", "v[child] > v[child + 1]", true),
        ("child + 1 < end &&", "child + 2 < end &&", true),
        ("child + 1 < end &&", "child < end &&", true),
        // The other way around, and as signed numbers.
        ("v[node] >= v[child]", "v[node] <= v[child]", true),
        ("v[node] >= v[child]", "v[node] as i32 >= v[child] as i32", true),
        // An element is lost, and another there twice.
        ("v.swap(node, child);", "v[node] = v[child];", true),
        // The first two are left as they are, or what was moved to the end is moved back.
        ("(1..len).rev()", "(2..len).rev()", true),
        ("sift_down(v, 0, end);", "sift_down(v, 0, end + 1);", true),
        // It is wrong only for one value.
        ("v[node] >= v[child]", "v[node] >= v[child] || v[node] == 0x1234_0000", true),
        // It is wrong only for one length, which no short slice has.
        ("sift_down(v, i, len);", "sift_down(v, i, if len == 1000 { 999 } else { len });", false),
        ("sift_down(v, i, len);", "if len != 1000 || i > 0 {\n            sift_down(v, i, len);\n        }", false),
    ]);
}

/// Sorts that then call themselves for a part of less than half, which changes nothing. What such
/// a call needs is changed only for 1000 elements, which no sample has, so only the proof can
/// notice.
#[test]
fn what_a_call_to_itself_needs_is_proven() {
    let arm = "stp x29, x30, [sp, #-32]!; stp x19, x20, [sp, #16]; mov x19, x0; mov x20, x1
        cmp x1, #2; b.lo 9f; mov x2, #1
        2: ldr w3, [x0, x2, lsl #2]; mov x4, x2
        3: sub x5, x4, #1; ldr w6, [x0, x5, lsl #2]; cmp w6, w3; b.ls 4f
        str w6, [x0, x4, lsl #2]; mov x4, x5; cbnz x4, 3b
        4: str w3, [x0, x4, lsl #2]; add x2, x2, #1; cmp x2, x1; b.ne 2b
        cmp x1, #3; b.lo 9f; sub x1, x1, #1; lsr x1, x1, #1; movz w9, #1000; cmp x20, x9
        add x10, x19, #2004; csel x0, x10, x0, eq
        bl quicksort
        9: ldp x19, x20, [sp, #16]; ldp x29, x30, [sp], #32; ret";
    let part = "add x10, x19, #2004; csel x0, x10, x0, eq";
    each_change_is_noticed(Arch::Aarch64, "quicksort", arm, &[
        // The same slice again, and a part of exactly half.
        (part, "csel x1, x20, x1, eq", false),
        (part, "movz w10, #500; csel x1, x10, x1, eq", false),
        // One element before the slice, one after it, and not from a whole element.
        (part, "sub x10, x19, #4; csel x0, x10, x0, eq", false),
        (part, "add x10, x19, #2008; csel x0, x10, x0, eq", false),
        (part, "add x10, x19, #2; csel x0, x10, x0, eq", false),
        // All of it before the slice, which leaves the slice as it should be. The address is only
        // used where it is a good one, so that nothing else is wrong with the call.
        (part, "lsr x11, x19, #12; sub x10, x19, #2000; cmp x11, #0; csel x10, x10, x19, ne
            cmp x20, x9; csel x0, x10, x0, eq", false),
        // The stack pointer is not aligned.
        ("bl quicksort", "sub sp, sp, #8; bl quicksort; add sp, sp, #8", false),
        // It relies on a register that any call may change.
        ("bl quicksort", "mov x12, #0; bl quicksort; ldr w9, [x19, x12, lsl #2]; str w9, [x19]", false),
    ]);
    let x86 = "push rbx; push r12; push rax; mov rbx, rdi; mov r12, rsi
        cmp rsi, 2; jb 9f; mov ecx, 1
        2: mov eax, dword ptr [rdi + 4*rcx]; mov rdx, rcx
        3: mov r8d, dword ptr [rdi + 4*rdx - 4]; cmp r8d, eax; jbe 4f
        mov dword ptr [rdi + 4*rdx], r8d; dec rdx; jne 3b
        4: mov dword ptr [rdi + 4*rdx], eax; inc rcx; cmp rcx, rsi; jne 2b
        cmp rsi, 3; jb 9f; dec rsi; shr rsi; cmp r12, 1000
        lea r10, [rbx + 2004]; cmove rdi, r10
        call quicksort
        9: pop rax; pop r12; pop rbx; ret";
    let part = "lea r10, [rbx + 2004]; cmove rdi, r10";
    each_change_is_noticed(Arch::X86_64, "quicksort", x86, &[
        (part, "cmove rsi, r12", false),
        (part, "mov r10d, 500; cmove rsi, r10", false),
        (part, "lea r10, [rbx - 4]; cmove rdi, r10", false),
        (part, "lea r10, [rbx + 2008]; cmove rdi, r10", false),
        (part, "lea r10, [rbx + 2]; cmove rdi, r10", false),
        (part, "mov r11, rbx; lea r10, [rbx - 2000]; shr r11, 12; cmove r10, rbx
            cmp r12, 1000; cmove rdi, r10", false),
        ("call quicksort", "push rax; call quicksort; pop rax", false),
        ("call quicksort", "mov r11d, 0; call quicksort; mov r9d, dword ptr [rbx + 4*r11]; mov dword ptr [rbx], r9d", false),
    ]);
    // Another function is not itself, also where it is called the same way. This one changes an
    // element, for a length that no sample calls it with.
    let with_helper = |arch: Arch, sort: &str, call: &str, helper: &str| {
        let sort = sort.replace(&format!("{call} quicksort"), &format!("{call} helper"));
        meets_spec(arch, &assembled(arch, "quicksort", &[("quicksort", &sort), ("helper", helper)], ""), spec("quicksort"))
    };
    proven(with_helper(Arch::Aarch64, arm, "bl", "ret"));
    proven(with_helper(Arch::X86_64, x86, "call", "ret"));
    not_proven(with_helper(Arch::Aarch64, arm, "bl", "cmp x1, #499; b.ne 1f; str wzr, [x0]; 1: ret"));
    not_proven(with_helper(Arch::X86_64, x86, "call", "cmp rsi, 499; jne 1f; mov dword ptr [rdi], 0; 1: ret"));
}

#[test]
fn wrong_searches_are_not_proven() {
    let arm = "mov x3, #0; mov x4, x1
        2: cmp x3, x4; b.hs 4f; sub x5, x4, x3; add x5, x3, x5, lsr #1
        ldr w6, [x0, x5, lsl #2]; cmp w6, w2; b.hs 3f
        add x3, x5, #1; b 2b
        3: mov x4, x5; b 2b
        4: mov x0, x3; ret";
    each_change_is_noticed(Arch::Aarch64, "lower_bound", arm, &[
        // After those that are equal, as signed numbers, and the other way around.
        ("b.hs 3f", "b.hi 3f", true),
        ("b.hs 3f", "b.ge 3f", false),
        ("b.hs 3f", "b.ls 3f", true),
        // One too far to each side.
        ("mov x4, x5", "subs x4, x5, #1; csel x4, x4, xzr, hs", true),
        ("add x3, x5, #1", "add x3, x5, #2", true),
        ("mov x4, x1", "add x4, x1, #1", true),
        ("mov x0, x3", "add x0, x3, #1", true),
        // It stops early, or never.
        ("cmp x3, x4", "add x7, x3, #1; cmp x7, x4", true),
        ("add x3, x5, #1", "mov x3, x5", false),
        // It is wrong only for one value, or for more elements than any test has.
        ("mov x3, #0", "mov x3, #0; movz w7, #0x1234, lsl #16; cmp w2, w7; csel x1, xzr, x1, eq", false),
        ("mov x4, x1", "mov w4, w1", false),
    ]);
    let x86 = "xor eax, eax
        2: cmp rax, rsi; jae 4f; mov rcx, rsi; sub rcx, rax; shr rcx; add rcx, rax
        cmp dword ptr [rdi + 4*rcx], edx; jae 3f
        lea rax, [rcx + 1]; jmp 2b
        3: mov rsi, rcx; jmp 2b
        4: ret";
    each_change_is_noticed(Arch::X86_64, "lower_bound", x86, &[
        ("jae 3f", "ja 3f", true),
        ("jae 3f", "jge 3f", false),
        ("lea rax, [rcx + 1]", "lea rax, [rcx + 2]", true),
        ("lea rax, [rcx + 1]", "mov rax, rcx", false),
        ("xor eax, eax", "xor eax, eax; inc rsi", true),
        ("xor eax, eax", "xor eax, eax; mov esi, esi", false),
    ]);
}

/// A callee that is wrong for one element, in a loop.
#[test]
fn wrong_callees_in_loops_are_refuted() {
    for arch in Arch::ALL {
        for opt in [Opt::O0, Opt::O3] {
            let mut file = build::executable_bytes(arch, opt).unwrap();
            let s = spec("hash_calls");
            let (code, _) = objfile::function(&file, s.name).unwrap();
            let all = verify::functions(arch, &code, s);
            let mix = all.iter().find(|f| f.name.contains("mix")).unwrap();
            let (mix, start) = objfile::function(&file, &mix.name).unwrap();
            // The multiplier's 0x1b3 becomes 0x1b1.
            let at = match arch {
                Arch::Aarch64 => mix.bytes.chunks(4).position(|c| c[1] & 0x7f == 0x36 && c[3] == 0xd2).unwrap() * 4,
                Arch::X86_64 => mix.bytes.windows(4).position(|w| w == [0xb3, 1, 0, 0]).unwrap(),
            };
            file[start + at] ^= if arch == Arch::Aarch64 { 0x40 } else { 2 };
            let (code, _) = objfile::function(&file, s.name).unwrap();
            refuted(meets_spec(arch, &code, s));
        }
    }
}
