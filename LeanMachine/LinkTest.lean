import Lean
import LeanMachine.Links
import LeanMachine.Compile

/-!
# Do the replacements of C functions have the right kind of result?

An `IO` action can fail, so its result has another form than that of a `BaseIO` action or
an ordinary function. A replacement of the wrong kind would give a wrong result, not a trap.
-/

namespace LeanMachine.LinkTest

open Lean Meta

/-- The monad that the result is in. -/
def effect (n : Name) : MetaM String := do
  let some c := (← getEnv).find? n | throwError "{n} does not exist"
  forallTelescope c.type fun _ r => return match r.getAppFn.constName? with
    | some m => if m ∈ [``IO, ``BaseIO, ``EIO, ``ST, ``EST] then m.toString else "pure"
    | none => "pure"

run_meta do
  let links := Std.HashMap.ofList links
  let mut seen : Std.HashSet String := {}
  for n in (← getEnv).constants.fold (fun ns n _ => ns.push n) (#[] : Array Name) do
    let some d := getExternAttrData? (← getEnv) n | continue
    let some (.standard _ f) := getExternEntryFor d `c | continue
    let some g := links[f]? | continue
    seen := seen.insert f
    let a ← effect n
    let b ← effect g
    if a != b then throwError "{f}: {n} is {a}, {g} is {b}"
  logInfo m!"{seen.size} of {links.size} replacements compared"
  for (f, g) in links do
    unless seen.contains f do logInfo m!"nothing refers to {f} ({g})"

end LeanMachine.LinkTest
