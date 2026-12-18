# Shared mutable state in Lean and Mathlib

What Lean's elaborator, Mathlib and Mathlib's dependencies share between tasks, and how each kind fits the rules in [section 4 of the specification](SPEC.md#4-tasks).

For now none of this matters in practice: Lean's tasks run as threads of one machine task, which may share references. It will when some of them run in parallel.

This comes from a text search, followed by reading the code around the matches. It shows where sharing is possible, not how often it happens, and may miss references hidden behind other abstractions. Versions: Lean v4.37.0-rc1, without the language server; Mathlib `31ce06ea` (19 November 2026) with its dependencies.

## Mathlib and its dependencies

| Kind | Examples | Fits? |
|---|---|---|
| Local to one run of a tactic | Search state of `ring`, `abel`, `field_simp`, `aesop` | Yes |
| Hooks and registries | `ringCleanupRef`, `nnrealToRealTransform`, `reassocImplRef`, `inclusionFamiliesRef`, Aesop's `declaredRuleSetsRef` | Yes, if frozen after import |
| Caches filled on first use | `findDeclsPerHead` (`#find`), `classProjectionsCache`, `forbiddenImportDirsCache`, `inLibraryRootMutex`, the rewrite suggestion indexes | As memo keys, once adapted |
| State that changes over time | `squeezeScopes`, `minImportsRef` | No |
| References given to child tasks | The error list in `foldImportedDecls`, the job counter in `#lint`'s `mapOnWorkers` | No; each task can return its part instead |
| Polling with `IO.hasFinished` | Click suggestions, ProofWidgets | No; used only in the editor |

The ones that don't fit belong to linters, search commands and editor tools. None was found in a tactic that proves goals, apart from `squeeze_scope`, which reports the lemmas `simp` used. `minImportsRef` depends on the order in which commands are checked; its linter is off by default.

## Lean

- **`realizeConst` and `realizeValue`** generate declarations on demand, through a map that all tasks share (`realizeMapRef`). The computation runs in a saved environment with saved options, not the caller's, so it has the shape of a memo key. The number of heartbeats used does depend on who asks first. Lean resets the counter afterwards for that reason.
- **`exact?` and `rw?`** keep an index of imported lemmas in a global reference, and evaluate more of it with each search. A memo key fits the initial index, but not the repeated updates.
- **Library suggestions** (`SharedCache`) compute a value once, but poll for completion and retry if the first caller is cancelled.
- **Cancellation tokens** hold a shared flag. If nothing is ever cancelled, it is constant.
- **`checkedInstsExt`** is a set of checks already passed, kept in the environment. It only saves time.
