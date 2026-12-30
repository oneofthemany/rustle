# Rustle

Rustle proves that the machine code `rustc` emits is correct, on aarch64 and x86-64. It
doesn't trust `rustc` or LLVM: it reads the compiled bytes of a function, runs them
symbolically, and asks Z3 whether any input gives a result that differs from a spec.

```
aarch64 bytes ─┐                                                  ┌─ meets the spec, for every input
               ├─ semantics → shared expressions → every path → Z3 ┤
x86-64 bytes  ─┘                                                  └─ or a counterexample
```

## Use

```sh
./scripts/setup.sh                     # Rust targets, and Z3 in .tools/
cargo run --release -- verify          # compile for both targets, and prove everything
cargo run --release -- verify FILE...  # check existing object files or executables
cargo run --release -- verify --only sum_for   # just one function
cargo run --release -- link x86_64 O3 FILE     # write an executable to check, or `emit` an object
```

`verify` compiles each function in `crates/subjects` for both targets, without optimization
and at O3. It proves that all four meet the spec in `crates/rustle/src/specs.rs`, and that
those without loops agree with each other. It exits with 0 only if everything is proven.
Code that is wrong is `WRONG`, with a call that shows it. Code that it can't check is
`REJECTED`.

`rustc` makes SIMD code of some at O3, such as `sum`. Those are also checked at `O3-scalar`, which is O3 with `-Cno-vectorize-loops -Cno-vectorize-slp`.

To add a function, write it in `crates/subjects/src/lib.rs` and its spec in `specs.rs`.

## What a proof covers

For every value of the arguments, and any garbage in the other registers, the function
returns what the spec says, returns to its caller, and restores the general-purpose
registers and stack pointer that the calling convention protects.

It never panics, for the arguments that the proof covers: a call to a panic function has to
be out of reach. That includes the bounds and overflow checks of unoptimized code.

It also uses memory safely:

- **Slices and references**: every access is inside of one that the caller passed, and only
  mutable ones are written. In the end, memory holds exactly what the spec says, and nothing
  else has changed.
- **Stack**: it only touches its own frame, never its caller's or its return address. It
  never relies on memory that it hasn't written, or on memory below the stack pointer, which
  a signal handler may overwrite at any time. x86-64 protects the first 128 bytes (the red
  zone), and aarch64 Linux protects none.

A proof assumes what Rust guarantees about references: they are aligned, not null, at most
`isize::MAX` bytes, and a mutable one overlaps no other. It also assumes that the stack has
room for the frame, that the stack pointer is aligned as the calling convention says, and that
nothing that the caller passes is in that frame.

### Calls

Unoptimized code calls many small library functions, such as those behind `for` loops,
iterators and closures. Rustle follows each call into the bytes of the function that is
called, in the same file, and runs those too. So nothing is assumed about a library function,
and it needs no spec. A callee has to return to where it was called, and what it does to
registers, the stack and lent memory is what the caller finds after it.

Following a call takes the callee's code, so a function in another file is `REJECTED`, unless
the call can't happen. In an executable everything is there.

### Loops

Proofs about loops cover every length, and that the loop ends. Rustle runs the code on
sample inputs, and guesses an invariant from what it sees: what each register and stack slot
holds after `k` elements, or that the lanes of some vector registers add up to the result so
far. Then Z3 proves by induction that it always holds, and that the
result follows. The samples and guesses are not trusted, since a bad one only means that there
is no proof. Then Rustle also looks for a counterexample among some short lengths. For a sort,
whose proof can take long, it tries up to 3 elements before the proof, and 4 after it fails.

### Searches, sorting and nested loops

Some functions are easier to describe by what is true in the end than by a formula for the
result. Their specs have a `Property`: a search returns the right position in a sorted slice,
and a sort leaves every two elements in order and each value as often as before.

Such a function may have several loops, also inside of each other. Each loop gets an
invariant about positions: how they compare, which ranges of elements are at most or at least
some value, which are sorted or a heap, and that no value got lost. Z3 proves for every path from one
loop to the next that the invariants hold again, for any two positions and any value. It also
proves that the loops end: on every such path, a list of positions gets smaller, compared from
its first entry on.

For heapsort, an invariant can say that each element of a range is at most its parent, except
around the one that is moving. That the first element of a heap is then the largest is a lemma,
and Z3 proves the step of its induction.

Quicksort calls itself. Rustle doesn't follow such a call, but takes it to do what the spec
says: its part of the slice is sorted, with the same elements, and nothing else has changed but
what any call may change. This is induction on the length, so Z3 has to prove for each such call
that its part is inside of the slice, from a whole element, and less than half as long, and that
the stack pointer is right. So the calls end, and the stack that they need grows only with the
number of times that the length can be halved: 8192 bytes for each, which the proof assumes there
is room for.

`guess.rs` finds the invariants from sample runs and is not trusted. `property.rs` does the proof.

What is trusted: the specs, the instruction semantics in `crates/rustle/src/arch`, the
symbolic executor with its calls, what stands for a call of a function to itself, the induction
in `loops.rs` and `property.rs`, with the lemma about heaps, how `solver.rs` asks its questions,
the ELF reader (`object`), the x86 decoder (`iced-x86`), and Z3. In `solver.rs` that includes the
translation of questions to integers (`ints.rs`), and that a proof counts again when the same
goal comes back with everything that it was proven from.

## Limits

- Without a `Property`, loops have to go through slices one element at a time, from the start,
  as `Fold` and `writes` in `specs.rs` describe. Unrolled loops and early exits are fine.
- With a `Property`, a function takes one slice of 32-bit integers, first, and compares
  unsigned. The invariants that Rustle can guess fit binary searches, simple sorts in place,
  heapsort and quicksort. Merges and the sorts of the standard library have not been tried.
- Z3 has limited time for each question, and starts again with other random seeds when it runs
  out. So a proof can still fail on a slow or busy computer. Quicksort is the hardest: with 20
  processors it takes from 8 minutes (x86-64 at O3) to 34 (x86-64 without optimization).
- SIMD is what `rustc` uses by default: NEON, and SSE2 but not AVX. Only integer moves,
  addition, subtraction and bitwise logic are modelled, not comparison, minimum or widening.
  A result that is split over lanes has to be a sum.
- Multiplication and division only of integers, and not everything about them that is true is
  easy for Z3. x86-64 has no division yet, and shifts there have to be by a constant.
- Recursion only of the function under test itself, if its spec is that of a sort, and each call
  is for less than half of its slice. So quicksort has to go round again for the longer part. On
  aarch64, a loop that comes after such a call, but isn't around it, may find no proof.
- No calls through a pointer that isn't known, such as `dyn`, and no more than 24 nested calls. A function is checked again for each place that calls it, so large programs
  would take long.
- Of global data, only constants. No array on the stack that is indexed by a variable. All
  stack frames together may have up to 4096 bytes.
- Slices and references are to integers. No structs, and no pointers to pointers.
- Integer arguments and results of 32 or 64 bits.
- No threads, timing or side channels.
- By default it checks object files from its own `rustc` run. To cover the bytes that
  you ship, give it the linked executable.

## Tests

```sh
cargo test -p rustle      # aarch64 semantics against this processor, if it is one
cargo test -p x86-oracle  # x86-64 semantics against QEMU (needs CMake and libclang)
```

- **Semantics**: random instructions run on the model and on the real thing from random
  states, and the registers, flags and memory that are compared have to match.
- **Corruption**: the subjects are linked into an executable, and each bit of each of them, and
  of every function that it calls, is flipped in turn. Where Rustle still finds the code
  correct, the processor or QEMU has to agree, on random slices too. With 20
  processors, these take about 50 minutes for aarch64 and two hours for x86-64.
  `-- --skip accepted` leaves them out, and `RUSTLE_SWEEP_STEP=101` tries only every 101st bit.
  `RUSTLE_SWEEP_PART=1/16` does the first of 16 parts, which together are the whole. Of
  searches and sorts, and what they call, only every 97th bit is flipped, since each proof
  takes seconds. If Z3 breaks down, the test fails, since nothing was checked then.
- **Rejection**: hand-written wrong code has to fail for the right reason.

The x86-64 semantics have not been compared with a real x86-64 processor.
