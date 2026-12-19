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

It is slow. The Prelude takes 1.9 billion machine steps, three to four minutes against four seconds for Lean. A small file that imports `Init` takes 25 to 45 seconds, of which about 10 go to loading.

What does not work yet:

- **Size.** Only `Init` has been tried. Loading it takes 12 million objects and over 2 GB. `import Lean` would need several times that, and Mathlib far more.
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
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |
| [`rust/`](rust/src/main.rs), [`Image.lean`](LeanMachine/Image.lean) | A faster implementation of the machine, and how it gets its programs |

The main proved result is `schedule_independence`: if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## Building

```
lake build       # also checks the proofs and runs the quick tests
tests/run.sh     # compiles files on the machine and compares; several minutes, up to 9 GB of memory
```

There are no dependencies beyond the Lean version in `lean-toolchain`. To compile a file and check the result:

```
ulimit -s unlimited
leanmachine=.lake/build/bin/leanmachine
$leanmachine compile FILE MODULE > out.ndjson   # on the machine; add --native to use Lean
$leanmachine check out.ndjson IMPORT...         # with Lean's kernel; name the modules that FILE imports
```

`check` lists the axioms that FILE itself declares. It doesn't list those that its proofs use from imported modules.
