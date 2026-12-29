# Lean4Lean

The type checker of [Lean4Lean](https://github.com/digama0/lean4lean), Mario Carneiro's port of
Lean's kernel to Lean, from commit `d0d21c1`. It is under the Apache License 2.0 (see `LICENSE`).
The machine uses it as its kernel.

These are only the files that are needed to check declarations, without the theory, the proofs
about the checker and the command. What was changed here:

- `EquivManager.lean` has its own union-find, with arrays, instead of the one in Batteries.
- `Environment/Basic.lean` calls Lean's private functions by the names that C++ code uses, instead
  of with `open private`. The code that imports modules is gone.
- `Environment.lean` does not check that the definitions that the checker computes itself, such as
  `Nat.add`, are the right ones, and allows declaring them. Lean's kernel does the same.
- `Environment.lean` lets the body of an unsafe definition, or of one in a mutual block, unfold
  what is being defined, as Lean's kernel does.
- `Inductive/Add.lean` checks first that the types being declared are always applied to the
  parameters, as Lean's kernel does.
- `Quot.lean` makes the last argument of `Quot.ind` explicit, as Lean's kernel does.
- `TypeChecker.lean` lost an example in a comment. `Methods.withFuel` makes the methods with one
  less fuel once, the first time that they are needed, instead of at each call.

`leanmachine kernel MODULE...` compares it with Lean's own kernel. Only
compiling `Init/Prelude.lean`, which declares `Quot`, tests that part.
