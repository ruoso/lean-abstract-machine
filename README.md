# An abstract machine for Lean

A specification of a machine that could run Lean's own elaborator, and therefore any custom tactic or syntax, **without giving that code access to the host**. The only things it would produce are messages, the kernel export (`lean4export` NDJSON) that independent proof checkers read, and compiled modules (`.olean`) in files that the host opens for it.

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
- A file that imports all of `Lean`, and defines a command and a term elaborator with its API. Only the compiler translated to Rust and the machine in Rust run it.

Lean's kernel then checks each result. Files with a mistake give the same error messages as Lean. The compiled modules (`.olean` and the files that Lean writes with it) hold the same values as Lean's, so a project can be built module by module on the machine. `leanmachine build DIR MODULE... --out=OUT` does that: it reads the imports at the top of each file in `DIR`, and compiles each module after those it imports, from the files it wrote for them. It runs none of the project's code itself. The tests build a small project of four modules with it, whose macros, notation, tactics and `initialize` blocks are used by the modules after them, and the results are the same as Lean's. Lean accepts the files that the machine writes too. For the test files they are byte for byte the same. For `Init/Prelude.lean` a few objects differ in where they are: Lean keeps two copies of the number 2^64, and the machine, which has no addresses for numbers, writes it once.

There are two implementations of the machine. The one in Lean is the reference. The one in Rust is faster, and the tests check that it prints the same after the same number of steps. Both are interpreters. The compiler can also be translated to Rust, so that the machine doesn't have to interpret it. For files with much to do, all are still slower than Lean itself:

| | Steps | Machine in Lean | Machine in Rust | Translated to Rust | Lean |
|---|---|---|---|---|---|
| `Init/Prelude.lean` | 1.9 billion | 170 s | 36 s | 5.9 s | 2.6 s |
| A small file that imports `Init` | 250 million | 29 s | 7.5 s | 1.2 s | 1.2 s |

The times here and below are from before the Rust implementations read only what they use of the imported files. That makes small files with imports faster, and costs about 5% where nothing is imported.

The times for Rust don't include writing the program's image, which takes about 5 seconds. An image can be used again for any file with the same imports.

The translated compiler is 12 million lines of Rust, in 269 crates that Cargo can build side by side. A full build takes about 14 minutes with 12 jobs on a processor with 8 cores and 16 threads, and makes a program of 320 MB that can compile any file. After that, Cargo only builds the crates that have changed, and those that depend on them. It builds incrementally, so those take much less: a change to one function in a crate that almost all others depend on takes about a minute. The build takes about 15 GB of disk.

It runs Lean's tasks in parallel, as Lean does. Seconds on the same processor, where Lean also writes the same output:

| | `--threads=1` | 16 threads | Lean |
|---|---|---|---|
| `Init/Prelude.lean` | 8.0 | 5.5 | 2.6 |
| `Init/Data/Nat/Lemmas.lean` | 10.8 | 4.9 | 2.5 |
| `Init/Data/Array/Lemmas.lean` | 31 | 11.7 | 4.6 |
| `Init/Data/BitVec/Lemmas.lean` | 55 | 16.1 | 9.9 |

Times in milliseconds for small programs:

| | Lean | Translated to Rust | Interpreted in Rust |
|---|---|---|---|
| `mix`: 64-bit arithmetic | 285 | 287 | 22151 |
| `closures`: a monad that isn't specialized | 93 | 234 | 964 |
| `fib`: calls, natural numbers | 54 | 122 | 2473 |
| `sort`: a million numbers | 120 | 378 | 3434 |
| `trees`: making and freeing objects | 31 | 62 | 951 |
| `strings`: pushing, splitting, joining | 188 | 622 | 5327 |
| `table`: a hash table | 59 | 275 | 1710 |
| `sieve`: a large array | 92 | 484 | 3522 |

What does not work yet:

- **Size.** The Rust implementations read only the parts of the imported files that the program uses, in blocks of 4 KB, and keep them in memory. With the compiler translated to Rust, a small file that imports `Init` takes 0.3 GB and 1.1 seconds. One that imports `Lean`, whose files have 57 million objects in 2 GB, takes 1.3 GB and about 4 seconds. Lean itself takes 0.1 GB and 0.8 seconds for that one. The machine in Lean still makes all values first: 3.6 GB for `Init`.
- **Mathlib.** Of 76 files tried with the compiler translated to Rust (Mathlib for `v4.37.0-rc1`, 74 of them chosen at random), all give the same output as Lean: the exported proofs, and the messages. That includes one with errors, because these files were compiled without Mathlib's own options, with both. Lake also built all of `Mathlib.Order.Filter.Basic` with the machine, with Mathlib's options and `lake build --no-cache`, so that the packages are compiled too and not downloaded: 241 modules of Mathlib and 242 of the packages it uses (Aesop, Batteries, ImportGraph and Qq). `scripts/compare-build.sh` finds 479 of them the same as the prebuilt files byte for byte, 2 of Batteries the same in their values (the machine cannot always tell which large numbers Lean has more than one copy of), and 2 of Mathlib the same but for numbers in names; none differ otherwise. Those two differ only in `.olean.private`, so what other modules import is the same. `scripts/check-build.sh` gives every export to Lean's kernel: 469 modules, 34202 declarations, accepted, and 14 with nothing to check. A small project of proofs that uses Mathlib (Euclid's theorem, an induction, `ring`, `nlinarith` and `norm_num`) then built with the machine, in the sandbox, with `include_str` reading ProofWidgets' files through the host: 1921 jobs, the modules of Mathlib it imports among them. Its own module is the same as Lean's byte for byte, and Lean's kernel accepts all 925 exports, 70058 declarations. Of the 663 Mathlib modules built by then, 660 are the same as the prebuilt files byte for byte and 2 the same but for numbers in names. `Mathlib.Tactic.NormNum.Ineq` differs from the prebuilt `.ilean`, but Lean itself, compiling it here on the same imports, writes the machine's. `Mathlib.Tactic.Linarith.Frontend` differs in compiled code: its declarations are the same, but two parameters of a function the compiler makes are in the other order. The names of the compiler's variables are numbered differently there, and the compiler orders some of them by their hash. The numbering first differs in `filterMinimizeFromLinarithConfig`, but only after the declarations before it: alone, it is the same. Most likely this is again the caches that depend on reference counts (below), though that is not shown.
  - In `Logic/Equiv/Basic` and `Order/WithBot` fresh names made in proofs have numbers one lower than Lean's: one renumbering, the same throughout, makes the files the same. What Lean's runtime shares, and so what it finds in its caches, depends on reference counts, which the machine does not have. In `Logic/Equiv/Basic` that is the cause: a `grind` there compares terms within a budget, and Lean remembers a compared pair only if both terms are shared, so its budget runs out where the machine's does not. If the machine remembers every pair, it makes one name fewer than Lean; if it remembers none, one more. `WithBot` is likely the same. This does not change what is proved: a comparison out of budget only makes Lean infer a type again, as Lean's own code must allow for. `tests/oleans.py --renumbered` compares modules up to such renumbering, and nothing else.
  - Getting this far needed Lean's budgeted comparisons, Lean's caching in `replace` and `instantiateMVars`, maximal sharing for `ShareCommon`, `evalConst` failing on initializers of the same module, a lock that can be released, and names ordered as Lean's runtime orders them: `grind` sorts the atoms of sums by it.

  A typical file takes about twice as long as with Lean, and the slowest 5 times. The tests do not include Mathlib, and only this small part of it has been tried.
- **Compiled modules and stock Lean.** A `.olean` file holds the module's code as well as its proofs. If stock Lean imports one that the machine wrote, it runs that code again with full access to the host. The protection only holds where every step that imports such files runs on the machine.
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
| [`InstantiateMVars.lean`](LeanMachine/InstantiateMVars.lean), [`Kernel.lean`](LeanMachine/Kernel.lean) | The same for metavariables, and for `casesOn` |
| [`Lean4Lean`](Lean4Lean/README.md) | The machine's kernel: the type checker of Lean4Lean, by Mario Carneiro, under its own license |
| [`Olean.lean`](LeanMachine/Olean.lean), [`Files.lean`](LeanMachine/Files.lean) | Loads compiled Lean files as input, and gives them to the program |
| [`Eval.lean`](LeanMachine/Eval.lean) | An interpreter, itself running on the machine, for macros and tactics of the file being compiled |
| [`Build.lean`](LeanMachine/Build.lean) | Builds a project, one module at a time, each on the machine |
| [`AsLean.lean`](LeanMachine/AsLean.lean), [`sysroot.sh`](scripts/sysroot.sh) | Compiles a module as Lake asks `lean` to, on the machine, and a toolchain for Lake with that in place of `lean` |
| [`Compile.lean`](LeanMachine/Compile.lean), [`Export.lean`](LeanMachine/Export.lean) | The programs that run on the machine: the compiler, and the export |
| [`Check.lean`](LeanMachine/Check.lean) | Has Lean's kernel check an export, outside the machine |
| [`IRTest.lean`](LeanMachine/IRTest.lean), [`KernelTest.lean`](LeanMachine/KernelTest.lean), [`MVarTest.lean`](LeanMachine/MVarTest.lean), [`LinkTest.lean`](LeanMachine/LinkTest.lean) | Comparisons with Lean: compiled functions, the kernel's verdicts and what it adds, metavariables, types of replaced functions |
| [`ToRust.lean`](LeanMachine/ToRust.lean), [`Types.lean`](LeanMachine/Types.lean), [`Bench.lean`](LeanMachine/Bench.lean) | Translation to Rust, what Lean's types say for it, and programs to try it with. The translated code uses [`rt.rs`](rust/src/rt.rs) and [`threads.rs`](rust/src/threads.rs) |
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |
| [`rust/`](rust/src/main.rs), [`Image.lean`](LeanMachine/Image.lean) | A faster implementation of the machine, and how it gets its programs |

The main proved result is `schedule_independence`: if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## Building

```
lake build       # also checks the proofs and runs the quick tests
tests/run.sh     # compiles files on the machine and compares; several minutes, up to 9 GB of memory
tests/compiler.sh  # translates the whole compiler to Rust and compiles files with it; 15 minutes, 13 GB of memory, 15 GB of disk
```

There are no dependencies beyond the Lean version in `lean-toolchain`, and Cargo for the machine in Rust. To compile a file and check the result:

```
ulimit -s unlimited
leanmachine=.lake/build/bin/leanmachine
$leanmachine compile FILE MODULE > out.ndjson   # on the machine; add --native to use Lean
                                                # --olean=PATH also writes the compiled module there
$leanmachine check out.ndjson IMPORT...         # with Lean's kernel; name the modules that FILE imports
```

To use the machine in Rust, write an image first:

```
(cd rust && cargo build --release)
$leanmachine compile FILE MODULE --image=program.img
rust/target/release/lean-machine program.img FILE MODULE > out.ndjson   # --olean=PATH as above
```

To use the translated compiler, build it once. Then write its arguments, which say what to import, once for each set of imports:

```
mkdir -p rust/target/compiler
$leanmachine compile FILE MODULE --rust=rust/target/compiler
(cd rust/target/compiler && cargo build --release -j 16)
$leanmachine compile FILE MODULE --args=program.args
rust/target/compiler/target/release/program --args=program.args FILE MODULE > out.ndjson   # --olean=PATH as above
```

To build a Lake project with the translated compiler in place of `lean`, make a toolchain for it once, and have Lake use it:

```
scripts/sysroot.sh /tmp/toolchain
LEAN_SYSROOT=/tmp/toolchain LAKE_OVERRIDE_LEAN=true lake build
```

Each module is compiled as Lake asks `lean` to, with the project's options, and writes the same files. It also writes its export for proof checkers next to its `.olean` file, as `.ndjson`. Lake itself, and the code of the lakefile, still run on the host. Lake compiles as many files at a time as there are processors, and has no option to compile fewer. Each can take 2 GB for a Mathlib file, so give `sysroot.sh` `--jobs=N` to run at most `N` of them on the machine at a time, and limit Lake's memory too (for example with `systemd-run --user --scope -p MemoryMax=16G`). To compare what it built with another build, such as Mathlib's prebuilt files, give `scripts/compare-build.sh` the two build directories, for example `.lake/build` of each, and of each package. Give it `--no-cache` (`lake build --no-cache`), or Lake downloads the packages' prebuilt files where it can, and the machine does not compile them. `scripts/check-build.sh PROJECT` gives every export that Lake wrote to Lean's own kernel.

A file can read other files than its imports, as `include_str` does and some of Mathlib's linters, only in the directories that `sysroot.sh` gets with `--read=DIR`, such as the project's own and those of its packages; without it, none. Each request, and what it found, is recorded next to the `.olean` file, as `.reads`. On Linux each run is also in a sandbox: namespaces of its own, an empty file system once it has opened its inputs and outputs, and a filter that allows only the system calls for computing, memory, threads and the files already open. A run that cannot have all of that does not start; give `sysroot.sh` `--sandbox=best` to run with what the system allows, which it reports, or `--sandbox=off`. See sections [6](docs/SPEC.md#6-host-interface) and [7](docs/SPEC.md#7-resources) of the specification.

`MODULE` is the name that the compiled module is imported by, which Lean also derives its contents from. `lean -o` takes it from the path of `FILE`, so `tests/Lib.lean` is `tests.Lib`.

`check` lists the axioms that FILE itself declares. It doesn't list those that its proofs use from imported modules.
