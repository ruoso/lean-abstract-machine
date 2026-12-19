import Lean

/-!
# What Lean's types say about results

The compiler's IR only says that a result is an object. An earlier phase of the compiler still has
its type in Lean, and the environment has that phase of all declarations.
-/

namespace LeanMachine.Types

open Lean Compiler

/-- What is known of a function's result: it is a constructor with at most `fields` fields, none of
them unboxed. -/
structure Small where
  fields : Nat
  /-- Whoever gets such a result takes it apart, whatever it is in a given program: the type only
  serves to return several things. -/
  always : Bool
  deriving Inhabited

/-- Types that the runtime implements in its own way. -/
def special : List Name :=
  [``Nat, ``Int, ``String, ``Array, ``ByteArray, ``FloatArray, ``Float, ``Float32, ``Thunk, ``Task]

/-- The entries of an extension that this module cannot name. -/
unsafe def entriesOf (env : Environment) (ext : Name) (α : Type) : IO (Array α) := do
  let some e := (← persistentEnvExtensionsRef.get).find? (privateToUserName ·.name == ext)
    | throw (.userError s!"no extension {ext}")
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do out := out ++ (unsafeCast (e.getModuleEntries env i) : Array α)
  return out

/-- The number of ordinary fields of a constructor, if it has no others. -/
def plain? (c : LCNF.CtorLayout) : Option Nat :=
  if c.ctorInfo.usize + c.ctorInfo.ssize = 0 then some c.ctorInfo.size else none

/-- The types whose constructors are all small. Not those that are recursive: the parts of a large
value have to be objects anyway. -/
unsafe def smallTypes (env : Environment) (most : Nat) : IO (Std.HashMap Name Small) := do
  let layouts : Std.HashMap Name LCNF.CtorLayout :=
    .ofList (← entriesOf env `Lean.Compiler.LCNF.ctorLayoutExt (Name × LCNF.CtorLayout)).toList
  let mut out := {}
  for (c, _) in layouts do
    let some (.ctorInfo c) := env.find? c | continue
    let some (.inductInfo t) := env.find? c.induct | continue
    if out.contains t.name || t.isRec || special.contains t.name then continue
    let some sizes := t.ctors.mapM fun c => layouts[c]?.bind plain? | continue
    let fields := sizes.foldl max 0
    -- A structure with one field is that field.
    if 0 < fields && fields ≤ most && !(sizes.length = 1 && fields = 1) then
      out := out.insert t.name { fields, always := t.name == ``EST.Out || t.name == ``EStateM.Result }
  return out

/-- The type that is left after `n` parameters. -/
def resultOf : Expr → Nat → Expr
  | .forallE _ _ b _, n + 1 => resultOf b n
  | t, _ => t

/-- The functions whose result has such a type. -/
unsafe def smallResults (env : Environment) (most : Nat) : IO (Std.HashMap Name Small) := do
  let types ← smallTypes env most
  let mut out := {}
  for i in [0:env.header.moduleNames.size] do
    for d in (LCNF.monoExt.getModuleEntries env i : Array (LCNF.Decl .pure)) do
      if d.params.size = 0 then continue
      if let .const t _ := (resultOf d.type d.params.size).getAppFn then
        if let some s := types[t]? then out := out.insert d.name s
  return out

end LeanMachine.Types
