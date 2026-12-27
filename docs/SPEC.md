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
| `nat n`, `int n` | Unbounded numbers |
| `uint ty n` | Unsigned integer of 8, 16, 32 or 64 bits, or `usize` (taken as 64). Signed ones are the same bits |
| `float bits`, `float32 bits` | Floating-point numbers |
| `ctor tag fields scalars id` | Constructor. `scalars` holds the bytes of its unboxed fields |
| `clo f args` | Function holding fewer arguments than it takes |
| `ref owner i`, `thunk owner i`, `cell owner i` | The `i`-th reference, thunk, and Lean task or promise created by machine task `owner` |
| `promise p`, `task t` | Names of a machine promise and a machine task |
| `erased` | A removed type or proof |
| `str s`, `array xs`, `bytes b` | String of Unicode characters, array of values, byte array |

A Lean promise is a `ctor` with a tag that Lean does not use, whose field is its `cell`. The cell alone is the promise's result.

**Loaded data.** Compiled Lean files don't say whether a small number is a `nat`, a small `uint`, an `int` or a constructor without fields, because Lean represents them all as the same tagged word. Such a word is loaded as a `nat`, and wherever the machine expects one of the others, it reads the number as that. A 64-bit `uint` or float that Lean has put in an object of its own is read in that form too. So a program that confuses these kinds gets an answer instead of a trap.

Values have no layout or reference count. `Bool` and other enumerations are `uint` values, as the compiler represents them. A `Char` is a `u32`, and a string position is a `nat` counting bytes of UTF-8.

**Addresses.** Lean's elaborator uses pointer equality to save work, so constructors have an allocation number, which stands in for the address. It counts the constructors made so far by the same task, so it is the same in every run. An object of an imported file has a number that follows from its place: each file takes as many numbers as it has words. So the number is known without reading what is before the object. Other values get a new number each time they are asked for one.

## 3. Programs and steps

Formalized. A program is a list of functions, each with an arity and a body. Variables refer to bindings by number, outermost first. A use can be marked as the last one: it moves the value out and leaves `erased`, so an array that nothing else holds can be updated in place.

- A body returns a variable, binds the result of an expression, branches on a constructor tag or `uint` value, declares or jumps to a join point, or is `unreachable`.
- A join point runs with the bindings from where it was declared, plus its parameters.
- Too few arguments to a closure give a closure; too many apply the result to the rest. A direct call must match the arity.
- Reaching `unreachable` traps.
- A function without parameters is a constant. Each task computes it once, when it is first needed.
- `setField`, `setScalar` and `setTag` replace a binding by an updated copy.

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

### Lean's own tasks and promises

Lean's `Task` and `IO.Promise` share references freely, so making each a machine task would trap. Instead, all of them run as **cooperative threads inside one machine task**. A thread runs until it waits for something unfinished; then the next one that is ready continues, in the order in which they became ready. There is one fixed schedule, so shared references are harmless. The cost is that nothing runs in parallel. Compiled programs can do without the fixed schedule: see [threads in compiled programs](#threads-in-compiled-programs).

Within these threads Lean's rules hold where they are deterministic: a second resolution of a promise is ignored, and `IO.getTaskState` answers for the fixed schedule. `waitAny` takes the first finished task in the list, or waits for the first. Each thread has its own standard streams. 

**Dropped promises.** In Lean, a promise that is no longer referenced can't be resolved, so its result becomes `none`. `realizeConst` relies on this: when there is no error to report, it just drops the promise of an error. Here, that happens when no thread can run. Each waiting thread whose promise can't be reached from any waiting thread or constant then gets `none`. The result of a promise doesn't count as a reference to it. If there is no such promise, the task traps with `deadlock`.

Machine tasks, promises and the memo table remain, for work that is known not to share references. Lean's code does not use them yet.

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

- **Parallelism.** Which of Lean's tasks could safely become machine tasks, and references created by `initialize` then have to be frozen after import.
- **Dropped machine promises.** Awaiting one that nobody can resolve is a deadlock. The rule above covers only Lean's own promises.
- **Compatibility.** Machine tasks trap on references that belong to others. [SHARED-STATE.md](SHARED-STATE.md) records what a search of the source found. How often it happens has to be measured, by running the elaborator and Mathlib's tactics with cross-task access logged.

## 5. Primitives

Formalized: numbers, strings, arrays, references, thunks and tasks. `Prim.lean` and `Sys.eval` in `Core.lean` give the meanings, and `FromIR.lean` lists the C functions they stand for.

- **The meaning is Lean's own definition** of the function that each C function replaces. This settles the edge cases, such as reading at a position inside a character. The exception is the string hash, which Lean leaves unspecified: here it is whatever the pinned version computes.
- **Where Lean relies on a proof, the machine checks.** Lean reads an array or string without a bounds check when it has a proof that the index is in range. Proofs are erased, so the machine checks, and traps if the index is out of range.
- **A panic continues with the default value**, as in Lean. The message becomes output.

**C++ functions are not primitives.** Operations on expressions, metavariable instantiation and the kernel are written in Lean instead (`Support.lean`, `InstantiateMVars.lean`, `Lean4Lean`) and run on the machine like any other code. A mistake there can give a wrong answer, but cannot reach anything a Lean program could not.

**The machine's kernel is a program, not a judge.** Tactics rely on the kernel to reject what is wrong while a file is compiled: Mathlib's `to_dual` first adds a simple translation of a proof, and makes a more careful one only if the kernel says no. So the machine has a kernel that checks, the type checker of [Lean4Lean](https://github.com/digama0/lean4lean). Nobody has to trust it: the external checker, which sees only the output, still decides. If this kernel were wrong, a file could fail to compile, or an export could be rejected later. It differs from Lean's in its limits: it ignores `maxHeartbeats`, `maxRecDepth` and cancellation, and stops at fixed limits instead.

Each primitive will need a signature, a meaning, its trap conditions and an effect class:

| Class | May | Examples |
|---|---|---|
| Pure | Compute a value from its arguments | Arithmetic, strings, arrays, expression operations |
| Task | Use the machine's own state | References, tasks, promises |
| Host | Use the interface in section 6 | Reading an input |

A user-supplied `@[extern]` outside the list traps when called. For `ptrAddrUnsafe` see section 2.

## 6. Host interface

Specified. This is the complete list:

- read one of the inputs supplied at the start (sources and dependencies);
- ask for a file by its path (`askFile`);
- write the export;
- write a message;
- write bytes at a position of an output file, which the host opened before the run (`writeFile`).

Time, randomness, heartbeats and platform queries return fixed values. Files, processes, environment variables, networking and native libraries don't exist. Messages and the export go to the output, or the export to an output file if the host opened one for it. Its inputs are values:

- the source, as a string;
- the compiled files of all imported modules, already decoded (`Olean.lean`). Lean's functions for files look in this list (`Files.lean`). A compiled file can only contain plain data; one with a function or reference in it is refused;
- a table from names to functions: the code of the imported modules that are part of the program;
- the names of the files that it can write, which may be none.

Lean's code also reads a few other files: `include_str` reads one next to the source, and some of Mathlib's linters read files of the project. For these the program asks the host, with the path as Lean's code gives it, and the host answers with the bytes of the file, says that it is a directory, or says that there is none. Lean's code sees no difference between that and a file that does not exist. The program cannot write these files, or list a directory. Which paths the host answers for is its own choice: none, unless it is told otherwise. Whatever it answers is part of the run's input, like the source, so a run that is repeated with the same answers does the same. The reference gets them from a record (`--answers`).

`lean-machine-host` answers for the files in the directories that `--read=DIR` names, and no others: a path that is not absolute is taken relative to the directory that Lake runs `lean` in, as Lean would, and links and `..` are followed before it is looked for in them. It writes each request and its answer next to the compiled module, in a file that ends in `.reads`, which is that record.

Output files are named by number, in the order of those names. The host decides which files these are, and opens them before the run, so a program cannot choose where it writes. The compiler uses them for the compiled module (`.olean`, and the other files that Lean writes with it), and for what `lean -i` and `lean -c` write, and for the export. Lean's code can also open one of them itself, to write it from the start: `Files.openFile` gives it a handle that writes there. `Files.saveRegion` writes them, as Lean's runtime does, using `shape`, a primitive that says how Lean's runtime would store a value: as a word, or as an object of some kind with its fields. It only reads. In the reference, writes collect in the heap until the runner carries them out. A file that the program never writes is removed, and so are all of them if the run does not succeed.

A project is built by one run for each module, in the order of their imports (`LeanMachine.Build`). The host only reads the imports at the top of each file, as Lean's build does, and runs none of the project's code. Each run is given the compiled files of the modules that its file imports, which earlier runs wrote, and the files for its own.

Lake can build a project the same way, with `lean-machine-host` in place of `lean` (`LeanMachine.AsLean`), and the compiler translated to Rust, `lean-machine-compiler`. Lake decides the order, and gives each run what Lean gets from it: the files of the imports, and the module's setup with the project's options, which the program gets as the first line of its input. Lake itself and the lakefile run on the host, outside the machine.

`Support.lean` contains the fixed answers. Nothing checks that an imported file was compiled from its source. The external checker has to check the imports as well.

## 7. Resources

Specified. An implementation must limit steps and memory, including call depth, and report exhaustion as an outcome of its own. Limits needn't agree between implementations. Open: whether counting them per task would extend schedule independence to runs that exhaust them. Starting a memo computation must then not count against the task that asked, since who asks first depends on the schedule.

References, thunks and finished tasks are never reclaimed in the current implementation.

**What the program can do on its own computer.** The machine has no operation that reaches anything else, but the program that runs it is an ordinary program, and a mistake in it could. So the one in Rust also shuts itself off, on Linux, with `--sandbox=require` (`rust/sandbox`), which `lean-machine-host` gives it. Before it starts any thread, it takes namespaces of its own for users, mounts, the network, IPC and the host name. It then opens all that it reads and writes: the image, the source, the imported files and the outputs. It then replaces the file system that it sees with an empty one that it cannot write, and from then on the kernel allows only the system calls that compute, allocate memory, run threads, and read and write the files that are open. Anything else ends it at once: opening a file, starting a program, making a socket. The requests for files go to the host on the standard error, and the answers come on the standard input, so they need nothing more. Files that it would remove at the end, the host removes. With `--sandbox=best`, it does what the system allows, which may be only the filter of system calls, and says which. `lean-machine-interp --sandbox-test=CALL` tries one forbidden call, and must be ended by it.

Two implementations exist: the runner in Lean, which is the reference, and one in Rust (`rust/`). The Rust one is safe code without dependencies, except for the calls to the system in `rust/sandbox`, the mapping of files into memory in `rust/map`, and the counting of references in `rust/rc`, but nothing about it is proved. It reads its program from an image that Lean writes. At the start it opens each imported file, checks its header, and maps it into memory, read-only. Its objects are then used where they are: a value of a file says only where the object is, and nothing is copied or made from it in advance. Programs that read the same files share their memory, and the parts that a program does not use are never read. A file that imports all of Lean uses about one in twenty of the 57 million objects in the files. An object is checked each time that the program reads it. For good files this cannot be told apart from reading everything. The reference refuses a damaged file at the start. The Rust one stops when it comes to the damage, with an error and without outputs, and does not notice damage in what it never uses, or a reference to the wrong place in a file that happens to look like an object. Such values are still only data, and an object can only refer to places before it, so none contains itself. A value of a file that the program changes is copied first, one object at a time, as Lean's runtime does with the objects of its files. The files must not change during the run. Each is looked at again at the end, and if its length, its times or its place on the disk differ, the outputs are removed. A file that gets shorter during the run ends it at once. Both number their allocations alike and count the same steps, so the tests compare step counts as well as output. They also compare each primitive operation on many arguments.

Array and string updates must take constant (amortized) time when the old value is no longer used. Moving a value at its last use achieves this in the runner. Stating it precisely is open.

## 8. From Lean's IR

Implemented in `FromIR.lean`, and tested by comparing results with Lean's own in `IRTest.lean`. Nothing is proved about the translation.

| IR | Becomes |
|---|---|
| `inc`, `dec`, `del` | Nothing |
| `isShared` | Always yes, so a program takes the path that copies |
| `set`, `setTag`, `uset`, `sset` | An updated copy, under the same name |
| `reset`, `reuse` | Plain construction |
| `box` | The same; `f._boxed` is the same function as `f` |
| `unbox` | The value, read as the type that is expected |
| An `@[extern]` function | The primitive for its C name, or a trap that names it |

Giving a name to an updated copy is right only if nothing else still refers to the old value, which the IR guarantees.

The IR doesn't count the references to a field that it only looks at. If one branch uses such a field and another doesn't, the translation adds a `drop` to the other one when it makes calls. Otherwise the function would still hold, say, a hash table while the function it calls updates it, and every such update would copy the table.

C functions that Lean exports itself are linked by name. Anything else is a trap when it is called.

Not supported yet:

- Arrays of floating-point numbers in compiled files.
- Processes, networking and the SAT solver, which are left out on purpose.

### From the machine to Rust

`ToRust.lean` writes a core program as Rust source. It adds nothing to what a program can do: the code has no `unsafe`, and uses the operations of the interpreter in Rust. Nothing about it is proved. The tests compare output and number of allocations with the interpreter.

It opens the compiled files that the program needs on up to eight threads. Any thread can read more of them later.

It differs from the machine in these ways:

- Steps aren't counted, so a limit on them needs something else, such as counting calls.
- Fixed-width numbers are checked when they are passed to a function. So a value of the wrong type can trap earlier.
- A chain of calls at the end of functions may use stack, unless a function calls itself.
- Lean's threads run in parallel, unless `--threads=1` asks for the order of the interpreter.

Much of the time of a compiled program can go to counting references, and to jumps that the processor guesses wrong. So the translation avoids both:

- Lean's types say which results are small: those of an inductive type that is not recursive, with at most three fields in each constructor and none of them unboxed. Such a result is a Rust struct with the tag, the fields and the allocation number, and takes no memory. Every step of `IO` and `MetaM` has one, `EST.Out`. Where it has to be an object after all, one is made with that number, so a program can't tell. For types whose values are often kept, this is only done for functions that always make a new constructor.
- A constructor in a variable is held in the same way if the code only takes it apart.
- Parameters without content (types, proofs, the state of the world) are not passed.
- A field is a Rust reference to the place in its constructor, if nothing uses it after the constructor is moved, changed or dropped. Otherwise it is a copy, which has to be counted.
- So is an element of an array, under the same conditions. Constants and literals stay until the program ends, so code that only looks at them uses references.
- If a constructor is dropped after its fields are read, they are moved out of it when nothing else refers to it.
- Each thread keeps up to 1024 empty objects of each size, and makes new ones from them. Lean's code says where an object can be used again (`reset`, `reuse`), but that only covers places near each other. An object gets a new allocation number, so a program can't tell.
- The same goes for closures. One with at most four values needs no other memory for them.
- Counting a reference less takes no jump table, because the count is at the same place in objects of every size.
- The functions that make and open objects exist once for each size. With a copy in every crate, the processor spends more time loading code than this saves.
- Branches on a literal are decided in the translation. Lean's code has many, because `isShared` always answers yes here.
- A join point gets numbers as numbers, if all jumps to it give one.
- The kinds of values are ordered so that one comparison tells which own memory, and which are constructors.

None of this has to be trusted to be safe. If a reference could outlive what it refers to, the program doesn't compile.

#### Threads in compiled programs

Compiled code can't leave a function in the middle and come back to it, so each of Lean's threads runs on one of the system's. `--threads=N` says how many run at the same time.

Values never change while two threads can see them, so sharing them needs nothing but reference counts that both can update. Updating a count atomically costs many times more than a plain update, so objects are counted in three ways, as in Lean's runtime (`rust/rc`):

- **local**, as every object starts: only the thread that made it counts it, with plain updates;
- **shared**: any thread counts it, atomically. An object becomes shared, with all that it refers to, before another thread can reach it: the result of a task or promise, a value put into a reference or thunk that another thread can reach. A shared object that only one reference reaches becomes local again before it is changed in place;
- **immortal**: nobody counts it, and it is never freed. The program's constants and literals become so, and so does whatever Lean gives `Runtime.markPersistent`, the environment after the imports among it (the operation `persist`; the reference and the interpreter in Rust run it as well, and nothing they do depends on it). A shared object that is made immortal gets a count far from the others, which updates that other threads have under way only move a little, as in Lean's runtime.

The closure of a new task is sent rather than shared: what only its reference reaches is in transit, and the thread that runs the task counts it from then on. What else it refers to is shared.

This needs no care to be safe. A local object's count is only written by its own thread: each copy or drop of a local object checks that, and ends the program if another thread does it, which would be a bug in the runtime. All counts are atomic numbers, so no update is lost to a race even then. The count is in a header that is the same for objects of every type, so that the code that copies and drops values does not depend on the type. The tests in `rust/rc` also run under Miri (`cargo +nightly miri test`, with `-Zmiri-ignore-leaks`, as immortal objects are never freed).

What does change is of two kinds:

| | How threads share it |
|---|---|
| Constants, thunks, results of tasks and promises | They get a value once. If two threads compute the same constant or thunk, the first to finish decides |
| References | Each has a lock. After `take` it is empty until a value is put back, and others wait for that. So `modify` is one step for them, as in Lean |
| Allocation numbers | Each thread takes a million at a time |
| Output, the queue of threads | A lock |

Rust checks that nothing else is shared.

A promise that nothing refers to any more gets the result `none` at once, as in Lean. There is a deadlock when no thread can run.

The order in which threads run can differ from run to run. So can what depends on it: which of two threads fills a table first, allocation numbers, and `IO.getTaskState`. Lean has the same freedom, and what it writes doesn't depend on it. The tests run files many times to see that this holds here too.

With `--threads=1` the order is the interpreter's, and so is the number of allocations. The tests use this to compare them. All threads then run on one processor, through `taskset` if there is one, because starting the next one on another takes longer.

A large program becomes many crates, because Rust compiles one crate mostly on one processor, and all of it in memory. Crates can't refer to each other in circles, so functions that call each other stay together: in all of Lean, 70 at most. `tests/compiler.sh` translates the whole compiler, builds it, and compiles files with it.

After a small change to the program, most crates should stay as they are, so that Cargo doesn't compile them again. So nothing in the text of a crate depends on the rest of the program:

- The number of a function comes from a hash of its name, not from its position.
- Each crate has its own tables of literals, constants and functions that it makes closures of. When the program starts, the runtime finds the position of each of those functions.
- The generator writes its plan to `plan.txt`. The next time, functions stay in the crates where they were, if the crates still don't refer to each other in circles.

Cargo does compile again the crates that depend on a changed one, even if nothing they use has changed. A change to the runtime or to the generator can still change everything.

The program is built for a fixed place in memory (`relocation-model=static`). Otherwise the code gets the address of everything in other crates from a table, which costs about 3% more instructions.

The translated compiler has all of Lean's functions, so that it can compile any file. Interpreted code calls them through a table by name, which is part of the binary (`functions.bin`, written by `LeanMachine/Functions.lean`) and is read where it is, without decoding: the operation `findFunction` searches it. A run finds only the functions of the modules that the file imports, which its arguments give as a set, because a file can declare the names of other modules itself.

### Code compiled during the run

Lean runs a file's own macros, notation and tactics while it compiles the rest of the file. `Eval.lean` interprets that code from its IR. The interpreter is a Lean program that runs on the machine, so the code it runs has no more power than any other. It calls functions of the program directly, through the table. It interprets everything else, including imported modules that aren't part of the program, whose `initialize` blocks it also runs. The machine has a few operations for it that make, read and update constructors at positions given as numbers.

Values are never updated in place in interpreted code, so a loop over a large array takes quadratic time there.

## 9. How far the compiler runs

`tests/run.sh` compiles files on the machine and with Lean itself, and compares the exports byte by byte. The export covers every constant, with binder names, annotations, metadata, and the code-generation helpers that checkers skip. This says nothing about features that those files don't use.
