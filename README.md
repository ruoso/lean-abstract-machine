# An abstract machine for Lean

A specification of a machine that could run Lean's own elaborator, and therefore any custom tactic or syntax, **without giving that code access to the host**. The only things it would produce are messages and the kernel export (`lean4export` NDJSON) that independent proof checkers read.

Building someone else's Lean proof today means running their code: tactics, macros and `initialize` blocks can all read files and start processes. Extensibility needs arbitrary *computation*, but not arbitrary *authority*. Here the machine simply has no operation that reaches the host, beyond a short fixed list.

Three independent parts give the overall guarantee:

1. the machine contains the code (this project);
2. an external checker validates the exported proof;
3. a person confirms the theorem statement and its axioms.

None of them requires trusting the Lean code being run.

## Status

Lean's own compiler runs on the machine, with limits. It compiles `Init/Prelude.lean`, the first file of Lean's library, and the result is **byte for byte what Lean itself produces**: 2351 constants. Lean's kernel then checks that output. It takes 1.9 billion machine steps, which is about three minutes, against four seconds for Lean.

What does not work yet:

- **Imports.** Only files that start with `prelude` and import nothing can be compiled.
- **Running code from the file being compiled.** A file that declares its own `syntax`, macro or tactic and uses it stops with a trap. Even `exact` and `rw` are declared that way, in `Init/Tactics.lean`, so tactic proofs are mostly out of reach until this works.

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
| [`Compile.lean`](LeanMachine/Compile.lean), [`Export.lean`](LeanMachine/Export.lean) | The programs that run on the machine: the compiler, and the export |
| [`Check.lean`](LeanMachine/Check.lean) | Has Lean's kernel check an export, outside the machine |
| [`IRTest.lean`](LeanMachine/IRTest.lean), [`KernelTest.lean`](LeanMachine/KernelTest.lean), [`MVarTest.lean`](LeanMachine/MVarTest.lean) | Comparisons with Lean: compiled functions, all its inductive types, metavariables |
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |

The main proved result is `schedule_independence`: if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## Building

```
lake build       # also checks the proofs and runs the quick tests
tests/run.sh     # compiles the Prelude on the machine and compares; about 3 minutes
```

There are no dependencies beyond the Lean version in `lean-toolchain`. To compile a file and check the result:

```
ulimit -s unlimited
leanmachine=.lake/build/bin/leanmachine
$leanmachine compile FILE MODULE > out.ndjson   # on the machine; add --native to use Lean
$leanmachine check out.ndjson                   # with Lean's kernel
```
