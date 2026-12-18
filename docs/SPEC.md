# Specification (draft)

Each section says whether it is **formalized** (in `LeanMachine/`), **specified** only here, or **open**.

## 1. Scope

The machine runs programs in Lean's compiler IR, as produced by Lean **v4.37.0-rc1**. The IR is not a stable format, so each version of this specification is tied to one Lean version.

The target is unmodified Lean and Mathlib source: the machine adapts to Lean, not the other way round. A change that source needs in order to run counts as a compatibility failure, to be recorded.

It promises:

- **No undefined behaviour.** Every state has a defined next step or outcome, for every program, including ill-typed ones.
- **Confinement.** A program affects the host only through the interface in section 6.
- **Schedule independence.** See section 4.

It does not promise that a program terminates, that its answer is right, or that a proof it exports is valid. The last is the external checker's job.

Types and proofs are erased before a program runs, so a false axiom or an `unsafeCast` can put any value anywhere. The machine therefore never relies on them: **every operation checks its operands, and traps if they don't fit.** It makes no use of Lean's `unsafe` marker.

## 2. Values

Formalized for the values below.

| Value | |
|---|---|
| `nat n` | Unbounded natural number |
| `uint ty n` | Unsigned integer of 8, 16, 32 or 64 bits, or `usize` (taken as 64) |
| `ctor tag fields` | Constructor |
| `clo f args` | Function holding fewer arguments than it takes |
| `ref owner i` | The `i`-th reference created by task `owner` |
| `promise p`, `task t` | Names of a promise and a task |
| `erased` | A removed type or proof |
| `str s` | String of Unicode characters |
| `array xs` | Array of values |

Values have no address, layout or reference count. `Bool` and other enumerations are `uint` values, as the compiler represents them. A `Char` is a `u32`, and a string position is a `nat` counting bytes of UTF-8. Still to add: `Int`, floats, byte arrays, thunks, and scalar constructor fields.

## 3. Programs and steps

Formalized. A program is a list of functions, each with an arity and a body. Variables refer to bindings by position, most recent first.

- A body returns a variable, binds the result of an expression, branches on a constructor tag or `uint` value, declares or jumps to a join point, or is `unreachable`.
- A join point runs with the bindings from where it was declared, plus its parameters.
- Too few arguments to a closure give a closure; too many apply the result to the rest. A direct call must match the arity.
- Reaching `unreachable` traps.

The expressions and the trap for each mismatch are listed in `Core.lean`. An operation the machine doesn't support is a trap that names it. Well-formedness is currently checked as the program runs; checking it once at load time is open.

## 4. Tasks

Formalized, generically: a *task language* says only which action a task wants next, so these results hold for any instruction set that fits `Action`.

At each step, any task that is able to may advance. Data crosses between tasks only as immutable values, in these ways:

1. the closure a task is started with;
2. the value it returns, by awaiting the task;
3. a promise, by awaiting the promise;
4. the value of a memo key, by asking for it.

Rules:

- **References belong to the task that created them.** Any use by another task traps.
- **A promise is resolved once.** A second resolution traps. (Lean ignores it, which makes the winner depend on timing.)
- **Whether something has finished is not observable**, only waited for.
- A trap in any task ends the run, and a program cannot catch one. Ordinary Lean exceptions are ordinary values, and are unaffected.
- A run succeeds when **every** task has finished, not just the root. Otherwise a background task could trap under one schedule and be cut off under another.
- If every unfinished task is waiting, the outcome is a deadlock.

Tasks and promises are named by their creator and a counter, or by a memo key, so names don't depend on the schedule.

### Memo table

Lean's elaborator shares work between tasks: the first to need a result computes it, and the others wait. The machine supports this directly. Asking for a key gives its value, starting the computation if nobody has.

- **The key is the computation**: a closure over plain data, with no reference, promise or task in it. Anything else traps. The computation is given the key and nothing else, so it can't depend on who asked first.
- It runs as a task of its own. If it traps, the run ends, as for any task.
- A program can't see whether a value was already there.
- Keys that need each other in a cycle never finish. This ends in a deadlock, under every schedule, unless something else traps or runs forever.

### Proved

| Theorem | Says |
|---|---|
| `step` (a total function) | Every state has a defined result for every task |
| `step_frame` | A step leaves other existing tasks unchanged, and never alters a resolved promise |
| `diamond` | Steps of different tasks commute, unless both resolve the same promise (the second traps) or both start the same memo key (either step has the effect of both) |
| `schedule_independence` | If some schedule succeeds or deadlocks after `n` steps, any partial run has taken at most `n` and can be completed to the same state |
| `stuck_unique` | Runs that succeed or deadlock agree on the final state and number of steps, so a program can't do one under one schedule and the other under another |
| `no_reachable_trap` | If some schedule succeeds or deadlocks, none can reach a trap |
| `getRef_foreign`, `setRef_foreign` | Using another task's reference traps |

Runs that trap may report different traps under different schedules. These theorems also don't cover resource limits (section 7).

### Open

- **Global references.** Lean's `initialize` creates references that all tasks use. The intended rule is that they are writable during initialization and import, then frozen. Memo computations may read them once frozen.
- **Dropped promises.** Lean's `Promise.result?` gives `none` if a promise is dropped unresolved, which exposes object lifetime. The machine needs a rule that doesn't, such as giving `none` when the responsible task ends.
- **Timing operations.** `IO.waitAny`, `IO.hasFinished`, `Promise.isResolved` and cancellation appear in Lean's source. Each needs a fixed meaning, such as `waitAny` always waiting for the first task listed. A fixed answer to `hasFinished` could make a polling loop run forever.
- **Compatibility.** The rules make violations trap; they don't show that real Lean code avoids them. [SHARED-STATE.md](SHARED-STATE.md) records what a search of the source found. How often it happens has to be measured, by running the elaborator and Mathlib's tactics with cross-task access logged.

## 5. Primitives

Formalized: arithmetic, comparison and bitwise operations on `nat` and `uint`, and the main operations on strings and arrays. `Prim.eval` in `Core.lean` gives the meanings, and `FromIR.lean` lists the C functions they stand for.

- **The meaning is Lean's own definition** of the function that each C function replaces. This settles the edge cases, such as reading at a position inside a character. The exception is the string hash, which Lean leaves unspecified: here it is whatever the pinned version computes.
- **Where Lean relies on a proof, the machine checks.** Lean reads an array or string without a bounds check when it has a proof that the index is in range. Proofs are erased, so the machine checks, and traps if the index is out of range.
- **A panic continues with the default value**, as in Lean. The message is lost for now.

 Each primitive will need a signature, a meaning, its trap conditions and an effect class:

| Class | May | Examples |
|---|---|---|
| Pure | Compute a value from its arguments | Arithmetic, strings, arrays, expression operations |
| Task | Use the machine's own state | References, tasks, promises |
| Host | Use the interface in section 6 | Reading an input |

A user-supplied `@[extern]` outside the list traps when called. Operations that reveal object identity (`ptrAddrUnsafe`, `isExclusiveUnsafe`, pointer equality) are open, because an address or reference count can differ between schedules.

## 6. Host interface

Specified. This is the complete list:

- read one of the inputs supplied at the start (sources and dependencies);
- write the export;
- write a message.

Time, randomness and platform queries return fixed values. Files, processes, environment variables, networking and native libraries don't exist. The formal core has no host operations yet. Open: how output from several tasks is ordered without depending on the schedule.

## 7. Resources

Specified. An implementation must limit steps and memory, including call depth, and report exhaustion as an outcome of its own. Limits needn't agree between implementations. Open: whether counting them per task would extend schedule independence to runs that exhaust them. Starting a memo computation must then not count against the task that asked, since who asks first depends on the schedule.

Array and string updates must take constant (amortized) time when the old value is no longer used. Always copying would give the same results, but is too slow to be usable. Stating this precisely is open.

## 8. From Lean's IR

Implemented in `FromIR.lean`, and tested by comparing results with Lean's own in `IRTest.lean`. Nothing is proved about the translation.

| IR | Becomes |
|---|---|
| `inc`, `dec`, `del` | Nothing |
| `isShared` | Always yes, so a program takes the path that copies |
| `set`, `setTag` | An updated copy, under the same name |
| `reset`, `reuse` | Plain construction |
| `box` | A check of the value's type; `f._boxed` is the same function as `f` |
| `unbox` | A check of the value's type |
| An `@[extern]` function | The primitive for its C name, or a trap that names it |

Giving a name to an updated copy is right only if nothing else still refers to the old value. The IR guarantees that the object isn't shared, but a join point declared earlier could still use the name. The translation rejects such a function.

Not supported yet: constructors with scalar fields (`uset`, `sset`, `uproj`, `sproj`), `Int` and floats. A constant is computed again each time it is used; Lean computes it once.
