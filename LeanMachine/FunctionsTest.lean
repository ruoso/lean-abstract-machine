import Lean
import LeanMachine.Functions

/-! # Tests of the table of functions by name, checked by `lake build`

The table that `LeanMachine/Functions.lean` writes, searched by its `find` (the reference for
`rust/src/functions.rs`, which has tests of its own), for names of Lean's own declarations: each is
found with its entry, but not if its module is not among those given, and other names are not. -/

namespace LeanMachine.FunctionsTest

open Lean LeanMachine.Core

/-- A name as the machine has it, with its hash first in its scalars. -/
def nameVal : Name → Val
  | .anonymous => .nat 0
  | n@(.str p s) => .ctor 1 #[nameVal p, .str s] (Functions.put64 .empty n.hash.toNat)
  | n@(.num p i) => .ctor 2 #[nameVal p, .nat i] (Functions.put64 .empty n.hash.toNat)

#eval show CoreM Unit from do
  let names := ((← getEnv).constants.toList.map (·.1)).toArray.qsort Name.lt |>.extract 0 30000
  -- Names with numbers, of which Lean's declarations have few, and one with a dot in a component.
  let names := names ++ #[`a.b ++ .mkNum `c 3, .mkNum .anonymous 7, .mkStr .anonymous "x.y", .anonymous]
  let entry (i : Nat) (n : Name) := (n, i % 7, i % 5, i)
  let entries := names.mapIdx entry
  let table := Functions.encode entries
  let all := Functions.modules (List.range 7).toArray
  for (n, m, arity, f) in entries do
    unless Functions.find table all (nameVal n) == some (arity, f) do
      throwError (s!"{n}: not found, or not as it was written")
    let others := Functions.modules ((List.range 7).toArray.filter (· != m))
    if (Functions.find table others (nameVal n)).isSome then
      throwError (s!"{n}: found without its module {m}")
    for other in [n ++ `missing, .mkNum n 1000000, .mkStr n ""] do
      if (Functions.find table all (nameVal other)).isSome then
        throwError (s!"{other}: found, but not in the table")
  IO.println s!"{entries.size} names, {table.size} bytes"

end LeanMachine.FunctionsTest
