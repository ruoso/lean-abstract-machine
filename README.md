# An abstract machine for Lean

A specification of a machine that could run Lean's own elaborator, and therefore any custom tactic or syntax, **without giving that code access to the host**. The only things it would produce are messages and the kernel export (`lean4export` NDJSON) that independent proof checkers read.

Building someone else's Lean proof today means running their code: tactics, macros and `initialize` blocks can all read files and start processes. Extensibility needs arbitrary *computation*, but not arbitrary *authority*. Here the machine simply has no operation that reaches the host, beyond a short fixed list.

Three independent parts give the overall guarantee:

1. the machine contains the code (this project);
2. an external checker validates the exported proof;
3. a person confirms the theorem statement and its axioms.

None of them requires trusting the Lean code being run.

## Status

Lean's own compiler runs on the machine. The tests compile these files and compare the result with Lean's own, and it is **byte for byte the same**:

- `Init/Prelude.lean`, the first file of Lean's library: 2351 constants.
- A file that imports `Init` and has proofs by `simp`, `omega` and `induction`, recursive definitions, and its own syntax, notation, macros and tactics.
- A file that imports a user-written module, whose macros and `initialize` block then run on the machine.

Lean's kernel then checks each result. Files with a mistake give the same error messages as Lean.

There are two implementations of the machine. The one in Lean is the reference. The one in Rust is faster, and the tests check that it prints the same after the same number of steps. Both are interpreters, and still much slower than Lean itself:

| | Steps | Machine in Lean | Machine in Rust | Lean |
|---|---|---|---|---|
| `Init/Prelude.lean` | 1.9 billion | 170 s | 36 s | 2.7 s |
| A small file that imports `Init` | 250 million | 29 s | 7.5 s | 1.2 s |

The times for Rust don't include writing the program's image, which takes about 5 seconds. An image can be used again for any file with the same imports.

There is also a translation from Lean to Rust, so that nothing needs to be interpreted. Times in milliseconds for small programs:

| | Lean | Translated to Rust | Interpreted in Rust |
|---|---|---|---|
| `mix`: 64-bit arithmetic | 285 | 292 | 22151 |
| `closures`: a monad that isn't specialized | 93 | 175 | 964 |
| `fib`: calls, natural numbers | 54 | 126 | 2473 |
| `sort`: a million numbers | 120 | 480 | 3434 |
| `trees`: making and freeing objects | 31 | 148 | 951 |
| `strings`: pushing, splitting, joining | 188 | 1122 | 5327 |
| `table`: a hash table | 59 | 331 | 1710 |
| `sieve`: a large array | 92 | 638 | 3522 |

The whole compiler becomes 9 million lines of Rust, in 164 crates that Cargo can build side by side. The build takes 10 minutes on a processor with 8 cores and 16 threads, and makes a program of 340 MB. Its initialization of Lean takes 0.11 s.

What does not work yet:

- **Running the translated compiler.** All of it builds, and runs Lean's initialization, with the same result as on the machine. But translated programs can't start threads or wait for them yet, which compiling a file needs.

- **Size.** Only `Init` has been tried. Loading it takes 12 million objects, and 1.3 GB in Rust or 3.6 GB in Lean. `import Lean` would need several times that, and Mathlib far more.
- **Compiled output.** The machine writes an export for proof checkers, but no `.olean` file, so imported modules still have to be compiled by Lean.
- **An independent checker.** The results have only been checked by Lean's own kernel, not by a separately written one.

The [specification](docs/SPEC.md) is a draft. The translation from Lean's compiler IR is tested but not proved correct.

| File | Contents |
|---|---|
| [`docs/SPEC.md`](docs/SPEC.md) | The specification, with what is and isn't formalized |
| [`Concurrent.lean`](LeanMachine/Concurrent.lean) | Tasks, promises, a shared memo table and scheduling, for any task language |
| [`Determinism.lean`](LeanMachine/Determinism.lean) | Proofs about the concurrent layer |
| [`docs/SHARED-STATE.md`](docs/SHARED-STATE.md) | What Lean and Mathlib share between tasks today, and how it fits |
| [`Core.lean`](LeanMachine/Core.lean), [`Value.lean`](LeanMachine/Value.lean), [`Prim.lean`](LeanMachine/Prim.lean) | The instruction set, its values and its primitive operations |
| [`Run.lean`](LeanMachine/Run.lean) | Runners: several schedules, and a fast one proved to be a run of the machine |
| [`FromIR.lean`](LeanMachine/FromIR.lean), [`Load.lean`](LeanMachine/Load.lean) | Translation from Lean's compiler IR, and building one program from all of Lean |
| [`Support.lean`](LeanMachine/Support.lean), [`Links.lean`](LeanMachine/Links.lean) | Lean's C++ functions rewritten in Lean, so that they run on the machine too |
| [`InstantiateMVars.lean`](LeanMachine/InstantiateMVars.lean), [`Kernel.lean`](LeanMachine/Kernel.lean) | The same for metavariables, and for what a declaration adds to the environment |
| [`Olean.lean`](LeanMachine/Olean.lean), [`Files.lean`](LeanMachine/Files.lean) | Loads compiled Lean files as input, and gives them to the program |
| [`Eval.lean`](LeanMachine/Eval.lean) | An interpreter, itself running on the machine, for macros and tactics of the file being compiled |
| [`Compile.lean`](LeanMachine/Compile.lean), [`Export.lean`](LeanMachine/Export.lean) | The programs that run on the machine: the compiler, and the export |
| [`Check.lean`](LeanMachine/Check.lean) | Has Lean's kernel check an export, outside the machine |
| [`IRTest.lean`](LeanMachine/IRTest.lean), [`KernelTest.lean`](LeanMachine/KernelTest.lean), [`MVarTest.lean`](LeanMachine/MVarTest.lean), [`LinkTest.lean`](LeanMachine/LinkTest.lean) | Comparisons with Lean: compiled functions, all its inductive types, metavariables, types of replaced functions |
| [`ToRust.lean`](LeanMachine/ToRust.lean), [`Bench.lean`](LeanMachine/Bench.lean) | Translation to Rust, and programs to try it with. The translated code uses [`rt.rs`](rust/src/rt.rs) |
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |
| [`rust/`](rust/src/main.rs), [`Image.lean`](LeanMachine/Image.lean) | A faster implementation of the machine, and how it gets its programs |

The main proved result is `schedule_independence`: if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## Building

```
lake build       # also checks the proofs and runs the quick tests
tests/run.sh     # compiles files on the machine and compares; several minutes, up to 9 GB of memory
tests/compiler.sh  # translates the whole compiler to Rust and builds it; ten minutes, 9 GB of memory
```

There are no dependencies beyond the Lean version in `lean-toolchain`, and Cargo for the machine in Rust. To compile a file and check the result:

```
ulimit -s unlimited
leanmachine=.lake/build/bin/leanmachine
$leanmachine compile FILE MODULE > out.ndjson   # on the machine; add --native to use Lean
$leanmachine check out.ndjson IMPORT...         # with Lean's kernel; name the modules that FILE imports
```

To use the machine in Rust, write an image first:

```
(cd rust && cargo build --release)
$leanmachine compile FILE MODULE --image=program.img
rust/target/release/lean-machine program.img FILE MODULE > out.ndjson
```

`check` lists the axioms that FILE itself declares. It doesn't list those that its proofs use from imported modules.
