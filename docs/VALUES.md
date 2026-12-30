# Values in one word

A proposal, with what is measured so far. Nothing here is implemented.

## Why

The interpreter in Rust (`rust/src/run.rs`) is 40 to 60 times slower than Lean on the small
programs, and runs a compile at about 15 ns a step. What makes it slow is not the loop: four
changes to it (keeping its registers in locals, splitting it into a small loop and the rest,
fusing frequent pairs of instructions, and a table of a function for each kind of instruction)
each made it slower or no faster. The work of each instruction is the cost. Reading a field
(`Proj`, 13.5% of the instructions of a compile) is about 60 instructions of the processor: a
jump table over the kinds of value (one for each number of fields, and the objects of files), a
borrowed view of the field, a call to count the new reference, a 16-byte move to take the
binding, and a push that checks the stack's capacity. In Lean it is a load and an increment.

A value (`Val`) is 16 bytes, an enum of 30 kinds, whose objects are `Rc<Obj<[Val; N]>>` of
several sizes. Every move, field, argument and push pays for that, in the interpreter and in the
translated compiler alike.

## The proposal

A value is one word, as in Lean's runtime: a pointer to an object, whose header has the
reference count, the kind, the tag, the number of fields and the allocation number, and whose
fields follow it in the same allocation; or a small number or enum in the word itself, marked by
its lowest bit. Reading a field is then a load and an increment, and moving a value is moving a
word.

This needs `unsafe` code. It would be in a crate of its own, as the mapping of files is in
`rust/map`, behind an interface that is safe to use, and the runtime crate stays
`#![forbid(unsafe_code)]`. The reference counts are not atomic in the interpreter, and atomic in
the translated compiler with threads, as now.

## What has to be decided

**Kinds.** Every reader checks the kind of what it gets, and traps (`notNat`, `notUInt`, ...)
at the step where the reference does. A word has room for a few bits of kind, but not for the
full-width numbers below as well. Two ways:

1. *The kind in the value.* Three low bits say what a word holds; numbers that do not fit in the
   rest are boxed. Every check stays where it is, and the traps stay the same.
2. *Types in the program.* Lean's IR has types: a binding is an object, or a `UInt64`, a `UInt8`,
   a `Float` and so on, unboxed. The image would keep them, a check when loading would make sure
   that each instruction gets what its type says, and a binding of a number type would be the
   number itself, with no tag and no box. This is what Lean does. A program that is not well
   typed is then refused when it is loaded, instead of trapping at a step; Lean's compiler does
   not make such programs, so for the programs that are run nothing changes.

**Full-width numbers.** `UInt64`, `USize`, `Float`, and natural numbers below 2^64 use all 64
bits. With 1 they are boxed when they do not fit, which allocates for most hashes: `mix`, all
64-bit arithmetic, would get slower. With 2 they are never boxed in bindings, only in fields of
objects and arguments of closures, as in Lean.

**Objects of files.** Today a region and a place in it. As a word, a pointer into the mapping,
with the region found from the address when it is needed (there are few, so a search is short),
and the checks of each read as now.

**Allocation numbers.** In the header, 48 bits, as now.

## How

Next to the current values, not in place of them: the new crate first, with its own tests, then
the interpreter on it, compared with the current one on every test, then the primitives and the
translated compiler. The current values go only when the tests pass on the new ones.

The choice between 1 and 2 decides most of the work: 2 changes the image and adds a check of
types when loading, but is the only one that gets numbers to the speed of Lean's.

## What was done: 1

`Val` is one word (`obj::Word`, in the crate `rust/obj`):

- natural numbers below 2^63 are in the word, with the lowest bit 1;
- other numbers of up to 57 bits are in the word, with 5 bits that say what they are: fixed-width
  numbers, integers, floats, constructors without fields, references of the interpreter, and
  objects of files (the number of the file in a table, and the place in it);
- anything else is a pointer to an object with a common header: a constructor, a number of 64 bits
  that did not fit (kept for the next when freed), or another value boxed with its type, checked by
  `TypeId` when it is read.

Code reads a value with `v()`, which gives a view with the old names (`V::Nat(n)`, `V::C(o)` …),
or with accessors for the common cases (`as_nat`, `as_obj`, `as_clo`, `uint`, `branch`), which
look at the word only.

Measured on the laptop, the same results everywhere:

| | before | one word |
|---|---|---|
| translated `mix` | 2.3–3.1 s | 0.56–0.96 s |
| translated `sieve` | 0.92–1.58 s | 0.45–0.77 s |
| translated `closures` | 0.38–0.58 s | 0.17–0.27 s |
| translated `sort`, `fib`, `trees`, `table`, `strings` | | 5–30% faster |
| compiler, `Par`, 16 threads | 13.9–14.3 s, 0.76 GB | 13.5–13.6 s, 0.68 GB |
| interpreter, `trees`, `closures` | | 5–15% faster |
| interpreter, `fib`, `sort`, `table` | | 5–15% slower |
| interpreter, `mix` | 8.2 s | 14.2 s |

The interpreter keeps every binding as a value, so each `UInt64` that uses all its bits is an
allocation: that is what 2 would remove. In the translated compiler such numbers are boxed only
where Lean boxes them too, mostly hashes, about 5% of `Par`.

## What was done: borrowed values in one word

A value that a function borrows (`B`) was a reference to the caller's `Val`, or a pair for an
object of a file. Passing a reference makes the caller keep the value in memory, where Rust
could have kept it in a register, and reading it is a load. Now `B` is the borrowed word itself
(`obj::Ref`): copied without counting, passed by value, and read without a load. An object of a
file is the immediate value that `Val` uses for one, so `B` has one form, and the readers are on
`B`; `Val`'s readers call them. A large number of a file, which needs memory, is made once per
thread and kept (`Region::at`).

Fixed-width operations (casts, signed arithmetic and comparisons, hash mixing) also take and give
machine words in translated code now, as unsigned arithmetic already did.

Measured on the laptop, best of three, interleaved:

| | before | fixed-width words | B in one word |
|---|---|---|---|
| compiler, `Par`, 1 thread | 36.7–36.9 s | 32.5–34.1 s | 23.4 s |
| compiler, `Par`, 16 threads | 13.2–13.9 s | 12.0–12.3 s | 8.7–8.9 s |
| translated `fib` | | 368 ms | 132 ms |
| translated `sort` | | 914 ms | 388 ms |
| translated `mix` | | 577 ms | 336 ms |
| translated `strings` | | 1468 ms | 857 ms |
| translated `sieve` | | 452 ms | 352 ms |

Lean takes 4.4 s on `Par` with one thread and 2.1 s with 16. The interpreter is unchanged.

## What was done: objects of files as pointers

An object of a file was an immediate value: the number of its file and its place in it. Every
read of one looked the file up in a table, checked the place, and decoded the header from the
file's bytes, out of line: about 4 G instructions of `Par`'s 71 G. Now, as in Lean's runtime, the
files of each module are mapped at the addresses they were written for (or copied elsewhere and
relocated, if those are taken), and a value of a file is a pointer to its object. Objects have
Lean's header byte for byte, so the tag, fields and scalars of an object of a file are read by
the same code as those of any other. Its count is 0, which means it is never freed or changed.

What is checked moved: an object is checked when a value is first made to refer to it, the root
of a file or what a field or element refers to (`obj::Span`). It has to be a value of a kind that
files have, whole, before the object that refers to it, in the same module's memory; a table of
which module each 64 KiB of memory is in gives that.

Measured on the laptop, `Par`, release builds with their own profiles, interleaved:

| | before | pointers |
|---|---|---|
| instructions, 1 thread | 71.5 G | 70.4 G |
| user time, 1 thread | 8.6–9.2 s | 8.4–9.1 s |
| wall time, 16 threads | 3.9–4.0 s | 4.0 s |
| memory, 1 thread | 1.49 GB | 1.51 GB |

Less than the slow paths cost: the check of each object reached is about 2.4 G instructions, as
many objects are reached only to be passed on, and much of its time is the first read of the
object's header, which the program would mostly do later anyway. Dropping and opening a value of
a file now goes through the code for objects, which is about 1 G more.

With `--trust-files` (`rust/trust`), what an object of a file refers to is not checked, as in
Lean's runtime: only its kind is read, to tell large numbers apart. On `Par` that is 67.8 G
instructions instead of 70.4 G, but no faster: 8.2–8.8 s against 8.3–8.4 s with one thread, 4.15
against 4.08 s with 16. The time of the check was mostly the wait for the object's header, which
is still read.
