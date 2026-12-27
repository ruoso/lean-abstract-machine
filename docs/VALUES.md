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
