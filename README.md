# An abstract machine for Lean

Building someone else's Lean proof today means running their code. Tactics, macros, `initialize` blocks and linters are ordinary programs that can read any file, open connections and start processes. Lean is extensible by design, and that needs arbitrary *computation*, but not arbitrary *authority*.

This project is a machine that runs Lean's own, unmodified elaborator, and with it any custom tactic or syntax, **with no access to the host**. It has no operation that reaches the host beyond a short, fixed list. A run produces only messages, compiled modules (`.olean`) in files that the host opened for it, and the kernel export (`lean4export` NDJSON) that independent proof checkers read. It drops into Lake in place of `lean`, and builds projects that depend on Mathlib, with the same results as Lean.

Three independent parts give the overall guarantee:

1. the machine contains the code (this project);
2. an external checker validates the exported proof;
3. a person confirms the theorem statement and its axioms.

None of them requires trusting the Lean code being run.

## What it does

- **Builds Lake projects that depend on Mathlib.** A small project of proofs (Euclid's theorem, a strong induction, `ring`, `nlinarith` and `norm_num`) builds with `lake build` and the machine in place of `lean`: 1921 jobs, including the Mathlib modules and packages it imports, all compiled from source on the machine. Its own module is **byte for byte the same as Lean's**, and Lean's kernel accepts all 925 exports, 70,058 declarations.
- **Gives the same files as Lean.** Of the 663 Mathlib modules built so far, 660 are byte for byte the same as Mathlib's prebuilt files, and 2 differ only in the numbers of fresh names. Of the 242 modules of Aesop, Batteries, ImportGraph and Qq that were compared, 240 are byte for byte the same and 2 the same in their values. The test files, among them `Init/Prelude.lean`, compile to the same exports as with Lean. The differences that remain are under [Limits](#limits).
- **Contains what it runs.** Lean's code on the machine has no file system, network, processes or environment. When it reads a file besides its imports, as `include_str` and some of Mathlib's linters do, it asks the host, which answers only for the directories it was given and records every answer. Around that, the program that runs the machine shuts itself into a sandbox on Linux, so that even a bug in the implementation of the machine finds no files, network or processes to reach.
- **Runs Lean's tasks in parallel.** The compiler translated to Rust uses several threads, as Lean does. On the machine as specified, results do not depend on the schedule: `schedule_independence`, proved in Lean, says that if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## How it contains the code

The [specification](docs/SPEC.md) defines the machine: its values, its instructions, the primitives, and the host interface, which is the complete list of what a program can do outside itself:

- read one of the inputs supplied at the start: the source, and the compiled files of its imports;
- ask the host for another file by its path;
- write a message, or the export;
- write bytes at a position of an output file that the host opened before the run.

Time, randomness and platform queries return fixed values. Anything else, Lean's code cannot even express on the machine: an `@[extern]` function outside the list traps. Lean's C++ runtime functions, such as the operations on expressions and metavariable instantiation, are rewritten in Lean and run on the machine like any other code. The kernel that tactics consult while a file is compiled is the type checker of [Lean4Lean](https://github.com/digama0/lean4lean), also on the machine. Nobody has to trust it: the external checker, which sees only the output, still decides.

**Files.** `lean-machine-host` answers the requests for files only under the directories that `--read=DIR` names, such as the project's and its packages', after following links and `..`. A path outside them looks to Lean's code like a file that does not exist. Every request and its answer is written next to the compiled module as `.reads`, so a run can be audited, and repeated: the reference implementation replays such a record.

**The sandbox.** The machine has no operation that reaches the host, but the program that implements it is ordinary code, and could have a bug. So on Linux it also takes namespaces of its own (users, mounts, network, IPC, host name), opens everything it reads and writes, moves into an empty file system that it cannot write, and installs a seccomp filter that allows only computing, memory, threads, and reading and writing the files already open. Opening a file, making a socket or starting a program then ends it. The tests check that each of these does, and that a module compiled in the sandbox is the same as one compiled without. The system calls are all in [`rust/sandbox`](rust/sandbox/src/lib.rs), the only unsafe code, with no dependencies.

## How it works

Lean's compiler produces an intermediate representation (IR) of every function, including the elaborator's own. The machine's programs are made from that IR, for all of Lean plus [`Compile.lean`](LeanMachine/Compile.lean), the program that compiles a file and writes the export. There are three ways to run them:

- **The reference**, in Lean ([`Core.lean`](LeanMachine/Core.lean), [`Run.lean`](LeanMachine/Run.lean)): the definition that the proofs are about. It is slow.
- **An interpreter in Rust** ([`rust/`](rust/src/main.rs)), which must print the same and end in the same way. Its objects have their addresses in memory for `ptrAddrUnsafe`, as in Lean, so the number of steps can differ a little. The tests compare the two, on whole compiles and on each primitive operation.
- **The compiler translated to Rust** ([`ToRust.lean`](LeanMachine/ToRust.lean)): 12 million lines in 269 crates, with Lean's types used to keep plain values unboxed. This is what Lake uses.

The machine has no addresses or reference counts, so where Lean's runtime behaves differently by them, as in its caches, the rewritten functions follow what Lean does as closely as can be told from outside. Imported files are mapped into memory, read-only, and their objects are used where they are, without copies, as Lean does: parallel builds share the memory of the files they import. Each object is checked when it is read: a damaged file ends the run without outputs, and so does one that changes during the run.

## Measurements

The compiler translated to Rust, as released (optimized by a profile of its runs, and across its crates), with one thread, compared with Lean on the same processor, an 8-core laptop (seconds, and peak memory):

| | Machine | Lean |
|---|---|---|
| A small file that imports `Init` | 0.4 s, 0.3 GB | 0.16 s, 0.3 GB |
| A file that imports all of `Lean` | 1.1 s, 1.5 GB | 0.6 s, 1.5 GB |

The sandbox adds about 0.1 s. A typical Mathlib file takes about twice as long as with Lean, and the slowest about 5 times. With several threads, as Lean uses:

| | `--threads=1` | 16 threads | Lean |
|---|---|---|---|
| `Init/Prelude.lean` | 5.4 | 3.9 | 2.0 |
| `Init/Data/Nat/Lemmas.lean` | 9.2 | 3.8 | 1.8 |
| `Init/Data/Array/Lemmas.lean` | 20.1 | 7.4 | 3.6 |
| `Init/Data/BitVec/Lemmas.lean` | 47 | 14.7 | 8.8 |

The three implementations, on files with much to do:

| | Steps | Machine in Lean | Machine in Rust | Translated to Rust | Lean |
|---|---|---|---|---|---|
| `Init/Prelude.lean` | 1.9 billion | 170 s | 36 s | 5.9 s | 2.6 s |
| A small file that imports `Init` | 250 million | 29 s | 7.5 s | 1.2 s | 1.2 s |

and on small programs, in milliseconds:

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

The last two tables, and the times for Mathlib, are from before the Rust implementations read only what they use of the imported files, which made small files with imports faster and costs about 5% where nothing is imported. The translated compiler takes about 14 minutes to build from scratch with 12 jobs on 8 cores, and 15 GB of disk; after a change, Cargo builds incrementally only what depends on it, often in about a minute.

## What has been compared

- **Lean's own files.** The tests compile `Init/Prelude.lean` (2351 constants); a file with proofs by `simp`, `omega` and `induction`, recursive definitions, and its own syntax, notation, macros and tactics; a file that imports a user-written module whose macros and `initialize` block then run on the machine; and a file that imports all of `Lean` and defines a command and a term elaborator with its API. The exports and compiled modules are the same as Lean's, and Lean's kernel accepts them. Files with a mistake give the same error messages. For `Init/Prelude.lean` the compiled module holds the same values, but a few objects are in other places: Lean keeps two copies of the number 2^64, and the machine, which has no addresses for numbers, writes it once.
- **Projects.** `lean-machine-dev build` builds a project module by module on the machine, and the tests build one whose macros, notation, tactics and `initialize` blocks are used by the modules after them. The tests also build a Lake project with Lean and with the machine, and compare every file, the messages, and what the project may and may not read.
- **Mathlib** (for `v4.37.0-rc1`). 76 files tried one by one, 74 of them at random, all give the same output as Lean. Lake then built `Mathlib.Order.Filter.Basic` with `--no-cache`, so that the packages are compiled too and not downloaded: 241 modules of Mathlib and 242 of its packages, with the results above. The project of proofs then built 422 more modules of Mathlib, and the packages that it adds, such as ProofWidgets, whose `include_str` the host answered. `scripts/compare-build.sh` compares a build with another, such as Mathlib's prebuilt files, and `scripts/check-build.sh` gives every export of a build to Lean's kernel. The tests do not include Mathlib.

## Limits

- **Differences that come from reference counts.** What Lean's runtime shares, and so what its caches find, depends on reference counts, which the machine does not have. In `Logic/Equiv/Basic` that is shown to be the cause of the renumbering: a `grind` there compares terms within a budget, and Lean remembers a compared pair only if both terms are shared, so its budget runs out where the machine's does not. If the machine remembers every pair, it makes one name fewer than Lean; if it remembers none, one more. `Order/WithBot` is likely the same. This does not change what is proved: a comparison out of budget only makes Lean infer a type again. One renumbering, the same throughout, makes those files the same, and `tests/oleans.py --renumbered` compares modules up to it. In `Mathlib.Tactic.Linarith.Frontend` the numbers of the compiler's variables differ, and since the compiler orders some of them by their hash, two parameters of a function it makes come out in the other order. The declarations are the same. The numbering first differs in `filterMinimizeFromLinarithConfig`, but only after the declarations before it, so most likely this is the same cause, though that is not shown.
- **Other differences.** `Mathlib.Tactic.NormNum.Ineq` differs from the prebuilt `.ilean`, but Lean itself, compiling it here on the same imports, writes what the machine writes. The packages that the project of proofs added have only been checked by Lean's kernel, not compared with prebuilt files.
- **Speed.** Usually twice Lean's time, up to 5 times, and more memory where imports are large. Each Mathlib module can take 2 GB.
- **What Lean's code can do with files.** Read files that the host answers for, and write the outputs. Listing a directory, making or renaming files, asking for the current directory, or starting a process stops the compile. None of what Mathlib runs here needed these. A path that is not absolute is taken relative to the directory that Lake runs `lean` in, as Lean would; the record of what was read does not say what that directory was.
- **The sandbox** needs Linux on x86-64, with unprivileged user namespaces allowed. Elsewhere a run does not start, unless given `--sandbox=best`, which uses what the system allows and says what that is. Ubuntu, since 23.10, allows them only to programs that an AppArmor profile lets have them: `scripts/apparmor.sh | sudo tee /etc/apparmor.d/lean-machine && sudo apparmor_parser -r /etc/apparmor.d/lean-machine` installs one for the programs where they are, in a release or a checkout.
- **Compiled modules and stock Lean.** A `.olean` file holds the module's code as well as its proofs. If stock Lean imports one that the machine wrote, it runs that code again with full access to the host. The protection only holds where every step that imports such files runs on the machine.
- **An independent checker.** The results have only been checked by Lean's own kernel, not by a separately written one.
- **Proofs about the implementation.** The [specification](docs/SPEC.md) is a draft. The concurrent layer has proofs, but the translation from Lean's compiler IR is tested, not proved correct, and so are the Rust implementations.

## Using it

```
lake build       # also checks the proofs and runs the quick tests
(cd rust && cargo test --workspace)   # the Rust code's unit tests; seconds
tests/run.sh     # the unit tests, then compiles files on the machine and compares; several minutes, up to 9 GB of memory
tests/compiler.sh  # translates the whole compiler to Rust and compiles files with it; 15 minutes, 13 GB of memory, 15 GB of disk
```

There are no dependencies beyond the Lean version in `lean-toolchain`, and Cargo for the machine in Rust. There are five programs:

| Program | What it is | Built by |
|---|---|---|
| `lean-machine-host` | What Lake runs in place of `lean`: it gives each module to the compiler, answers its requests for files, and records them | `lake build lean-machine-host` |
| `lean-machine-compiler` | Lean's compiler translated to Rust, which compiles each module in the sandbox | Cargo, in `rust/target/compiler` |
| `lean-machine-check` | Lean's kernel, on an export for proof checkers | `lake build lean-machine-check` |
| `lean-machine-dev` | For developers: the machine in Lean, and what writes the programs for the others | `lake build lean-machine-dev` |
| `lean-machine-interp` | For developers: the interpreter in Rust | Cargo, in `rust` |

### Releases

Each tag `v*` publishes a release, `lean-machine-VERSION-lean-LEAN-linux-x86_64.tar.zst`, which
`.github/workflows/release.yml` builds and tests; every push to `main` keeps one as an artifact of
its run. It holds `lean-machine-host`, `lean-machine-check`, the translated compiler and
`scripts/sysroot.sh`, and works wherever it is unpacked, on Linux with glibc 2.34 or later. It
needs no Lean source, but it only works with the Lean version that it names, which elan installs
as for any project:

```
zstd -dc lean-machine-*.tar.zst | tar -xf -
lean-machine-*/scripts/sysroot.sh ~/lean-machine-toolchain --read=PROJECT
cd PROJECT && LEAN_SYSROOT=~/lean-machine-toolchain LAKE_OVERRIDE_LEAN=true lake build
```

`scripts/package.sh` makes one from a checkout where `tests/compiler.sh` has run, and
`tests/release.sh` tests one from outside the checkout.

To compile a file and check the result:

```
ulimit -s unlimited
dev=.lake/build/bin/lean-machine-dev
$dev compile FILE MODULE > out.ndjson   # on the machine; add --native to use Lean
                                        # --olean=PATH also writes the compiled module there
.lake/build/bin/lean-machine-check out.ndjson IMPORT...   # with Lean's kernel; name the modules that FILE imports
```

To use the machine in Rust, write an image first:

```
(cd rust && cargo build --release)
$dev compile FILE MODULE --image=program.img
rust/target/release/lean-machine-interp program.img FILE MODULE > out.ndjson   # --olean=PATH as above
```

To use the translated compiler, build it once. Then write its arguments, which say what to import, once for each set of imports:

```
mkdir -p rust/target/compiler
$dev compile FILE MODULE --rust=rust/target/compiler
(cd rust/target/compiler && cargo build --release -j 16)
$dev compile FILE MODULE --args=program.args
rust/target/compiler/target/release/lean-machine-compiler --args=program.args FILE MODULE > out.ndjson   # --olean=PATH as above
```

To build a Lake project with the translated compiler in place of `lean`, make a toolchain for it once, and have Lake use it. `--read` names the directories whose files the project may read, such as its own and those of its packages:

```
scripts/sysroot.sh /tmp/toolchain --read=PROJECT
LEAN_SYSROOT=/tmp/toolchain LAKE_OVERRIDE_LEAN=true lake build --no-cache
```

Each module is compiled as Lake asks `lean` to, with the project's options, and writes the same files. It also writes its export for proof checkers next to its `.olean` file, as `.ndjson`. Lake itself, and the code of the lakefile, still run on the host. Lake compiles as many files at a time as there are processors, and has no option to compile fewer. Each can take 2 GB for a Mathlib file, so give `sysroot.sh` `--jobs=N` to run at most `N` of them on the machine at a time, and limit Lake's memory too (for example with `systemd-run --user --scope -p MemoryMax=16G`). To compare what it built with another build, such as Mathlib's prebuilt files, give `scripts/compare-build.sh` the two build directories, for example `.lake/build` of each, and of each package. Give it `--no-cache` (`lake build --no-cache`), or Lake downloads the packages' prebuilt files where it can, and the machine does not compile them. `scripts/check-build.sh PROJECT` gives every export that Lake wrote to Lean's own kernel.

Without `--read`, a file can read nothing besides its imports. Each request, and what it found, is recorded next to the `.olean` file, as `.reads`. Each run is in the sandbox, and one that cannot have all of it does not start: give `sysroot.sh` `--sandbox=best` to run with what the system allows, which it reports, or `--sandbox=off`. See sections [6](docs/SPEC.md#6-host-interface) and [7](docs/SPEC.md#7-resources) of the specification.

`MODULE` is the name that the compiled module is imported by, which Lean also derives its contents from. `lean -o` takes it from the path of `FILE`, so `tests/Lib.lean` is `tests.Lib`.

`lean-machine-check` lists the axioms that FILE itself declares. It doesn't list those that its proofs use from imported modules.

## Files

| File | Contents |
|---|---|
| [`docs/SPEC.md`](docs/SPEC.md) | The specification, with what is and isn't formalized |
| [`Concurrent.lean`](LeanMachine/Concurrent.lean) | Tasks, promises, a shared memo table and scheduling, for any task language |
| [`Determinism.lean`](LeanMachine/Determinism.lean) | Proofs about the concurrent layer |
| [`docs/SHARED-STATE.md`](docs/SHARED-STATE.md) | What Lean and Mathlib share between tasks today, and how it fits |
| [`docs/UPGRADING.md`](docs/UPGRADING.md) | How the project follows Lean upstream: what depends on Lean's version, and the steps of a bump |
| [`docs/PRECOMPILE.md`](docs/PRECOMPILE.md) | An idea for later: translating modules beyond Lean's own, such as Mathlib's tactics, which are interpreted today |
| [`docs/VALUES.md`](docs/VALUES.md) | A proposal: values in one word, as in Lean's runtime, and what has to be decided first |
| [`Core.lean`](LeanMachine/Core.lean), [`Value.lean`](LeanMachine/Value.lean), [`Prim.lean`](LeanMachine/Prim.lean) | The instruction set, its values and its primitive operations |
| [`Run.lean`](LeanMachine/Run.lean) | Runners: several schedules, and a fast one proved to be a run of the machine |
| [`FromIR.lean`](LeanMachine/FromIR.lean), [`Load.lean`](LeanMachine/Load.lean) | Translation from Lean's compiler IR, and building one program from all of Lean |
| [`Support.lean`](LeanMachine/Support.lean), [`Links.lean`](LeanMachine/Links.lean) | Lean's C++ functions rewritten in Lean, so that they run on the machine too |
| [`InstantiateMVars.lean`](LeanMachine/InstantiateMVars.lean), [`Kernel.lean`](LeanMachine/Kernel.lean) | The same for metavariables, and for `casesOn` |
| [`Lean4Lean`](Lean4Lean/README.md) | The machine's kernel: the type checker of Lean4Lean, by Mario Carneiro, under its own license |
| [`Olean.lean`](LeanMachine/Olean.lean), [`Files.lean`](LeanMachine/Files.lean) | Loads compiled Lean files as input, and gives them to the program |
| [`Eval.lean`](LeanMachine/Eval.lean) | An interpreter, itself running on the machine, for macros and tactics of the file being compiled |
| [`Build.lean`](LeanMachine/Build.lean) | Builds a project, one module at a time, each on the machine |
| [`AsLean.lean`](LeanMachine/AsLean.lean), [`HostMain.lean`](HostMain.lean), [`sysroot.sh`](scripts/sysroot.sh) | Compiles a module as Lake asks `lean` to, on the machine, and a toolchain for Lake with that in place of `lean` |
| [`Compile.lean`](LeanMachine/Compile.lean), [`Export.lean`](LeanMachine/Export.lean) | The programs that run on the machine: the compiler, and the export |
| [`Check.lean`](LeanMachine/Check.lean), [`CheckMain.lean`](CheckMain.lean) | Has Lean's kernel check an export, outside the machine: `lean-machine-check` |
| [`IRTest.lean`](LeanMachine/IRTest.lean), [`KernelTest.lean`](LeanMachine/KernelTest.lean), [`MVarTest.lean`](LeanMachine/MVarTest.lean), [`LinkTest.lean`](LeanMachine/LinkTest.lean) | Comparisons with Lean: compiled functions, the kernel's verdicts and what it adds, metavariables, types of replaced functions |
| [`ToRust.lean`](LeanMachine/ToRust.lean), [`Types.lean`](LeanMachine/Types.lean), [`Bench.lean`](LeanMachine/Bench.lean) | Translation to Rust, what Lean's types say for it, and programs to try it with. The translated code uses [`rt.rs`](rust/src/rt.rs) and [`threads.rs`](rust/src/threads.rs) |
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |
| [`rust/`](rust/src/main.rs), [`Image.lean`](LeanMachine/Image.lean) | A faster implementation of the machine, and how it gets its programs |

