import LeanMachine.Check

/-!
# lean-machine-check

`lean-machine-check FILE [MODULE...]` gives each declaration of an export for proof checkers, as
the machine writes it, to Lean's own kernel, for a file that imports these modules, which are found
as Lean finds them. It runs outside the machine, and runs none of the project's code: the imported
modules are only read. See `LeanMachine.Check`.
-/

open Lean LeanMachine

def main (args : List String) : IO UInt32 := do
  let file :: imports := args | throw (.userError "usage: lean-machine-check FILE [MODULE...]")
  initSearchPath (← findSysroot)
  let s ← Check.check (← IO.FS.readFile file) (imports.map (·.toName)).toArray
  IO.println s!"{s.checked} declarations checked, {s.skipped} unsafe or partial ones skipped, axioms: {s.axioms}"
  return 0
