# An abstract machine for Lean

A specification of a machine that could run Lean's own elaborator, and therefore any custom tactic or syntax, **without giving that code access to the host**. The only things it would produce are messages and the kernel export (`lean4export` NDJSON) that independent proof checkers read.

Building someone else's Lean proof today means running their code: tactics, macros and `initialize` blocks can all read files and start processes. Extensibility needs arbitrary *computation*, but not arbitrary *authority*. Here the machine simply has no operation that reaches the host, beyond a short fixed list.

Three independent parts give the overall guarantee:

1. the machine contains the code (this project);
2. an external checker validates the exported proof;
3. a person confirms the theorem statement and its axioms.

None of them requires trusting the Lean code being run.

## Status

Early. The [specification](docs/SPEC.md) is a draft, and only a small core is formalized. It runs the compiler's own output for small functions on numbers, lists, arrays and strings, and gets the same results as Lean. Constructors with scalar fields, floats, `Int` and all `IO` are still missing, so larger programs don't run yet.

| File | Contents |
|---|---|
| [`docs/SPEC.md`](docs/SPEC.md) | The specification, with what is and isn't formalized |
| [`Concurrent.lean`](LeanMachine/Concurrent.lean) | Tasks, promises, a shared memo table and scheduling, for any task language |
| [`Determinism.lean`](LeanMachine/Determinism.lean) | Proofs about the concurrent layer |
| [`docs/SHARED-STATE.md`](docs/SHARED-STATE.md) | What Lean and Mathlib share between tasks today, and how it fits |
| [`Core.lean`](LeanMachine/Core.lean) | A small instruction set: closures, constructors, references |
| [`Run.lean`](LeanMachine/Run.lean) | An executable runner with several schedules |
| [`FromIR.lean`](LeanMachine/FromIR.lean) | Translation from Lean's compiler IR |
| [`IRTest.lean`](LeanMachine/IRTest.lean) | Compiled Lean functions, compared with Lean's own results |
| [`Test.lean`](LeanMachine/Test.lean) | Tests, checked during the build |

The main result so far is `schedule_independence`: if any schedule runs a program to success, or to a deadlock, then every schedule can only end in that same state, after the same number of steps, and none of them can trap.

## Building

```
lake build
```

This also checks the proofs and runs the tests. There are no dependencies beyond the Lean version in `lean-toolchain`.
