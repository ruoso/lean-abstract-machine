import LeanMachine.FromIR
import LeanMachine.Run

/-!
# Whole Lean programs

Builds one program from everything a set of Lean modules contains, starting with
what their initializers do.
-/

namespace LeanMachine.Load

open Lean
open LeanMachine.Core (Program Fn Body Var FnId)

/-- All code in the given environment, which must have been imported with its IR. -/
def sourceOf (env : Environment) : FromIR.Source := Id.run do
  let mut code : Std.HashMap Name IR.Decl := {}
  let mut exported : Std.HashMap String Name := {}
  for i in [0:env.header.moduleNames.size] do
    let ir : Array IR.Decl := IR.declMapExt.getModuleIREntries env i
    for d in (IR.declMapExt.getModuleEntries env i : Array IR.Decl) do
      code := code.insert d.name d
      if let some c := getExportNameFor? env d.name then
        exported := exported.insert (c.toString (escape := false)) d.name
    for d in ir do
      code := code.insert d.name d
      if let some c := getExportNameFor? env d.name then
        exported := exported.insert (c.toString (escape := false)) d.name
  return { decl? := (code[·]?), exported? := (exported[·]?) }

/-- What to run before the program: an action, and the constant that its result defines. -/
structure Init where
  action : Name
  result? : Option Name

/-- The initializers of all modules, in the order Lean runs them. Those of `first` come first. -/
def initializers (env : Environment) (first : Name) : Array Init := Id.run do
  let mut early := #[]
  let mut out := #[]
  for m in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    let entries : Array (Name × Name) := builtinInitAttr.ext.getModuleEntries env i
    let regular : Array (Name × Name) := regularInitAttr.ext.getModuleEntries env i
    for (d, f) in entries ++ regular do
      let init : Init := if f.isAnonymous then ⟨d, none⟩ else ⟨f, some d⟩
      if m == first then early := early.push init else out := out.push init
  return early ++ out

structure Built extends FromIR.Result where
  start : FnId

/-- Run an `IO` action and continue with its result, or trap if it fails. The result is the
binding at `depth + 1` or `depth + 2`, depending on how the action was compiled. -/
def runIO (program : Program) (id : FnId) (depth : Nat) (what : String) (k : Nat → Body) : Body :=
  let finish (r : Nat) : Body :=
    .case r [(0, .bind (.proj 0 ⟨r, true⟩) (k (r + 1)))] (some (.missing s!"{what} failed"))
  .bind (.lit .unit) <|
    if (program[id]?.map (·.arity)).getD 1 = 0 then
      .bind (.const id) <| .bind (.ap ⟨depth + 1, true⟩ #[⟨depth, false⟩]) (finish (depth + 2))
    else .bind (.fap id #[⟨depth, false⟩]) (finish (depth + 1))

/-- A program that runs all initializers and then `main`, an `IO` action on one argument. -/
def build (env : Environment) (main : Name) (first : Name := .anonymous) : Built := Id.run do
  let src := sourceOf env
  let inits := initializers env first
  let mut roots := #[main]
  for i in inits do
    roots := roots.push i.action
    if let some r := i.result? then roots := roots.push r
  let r := FromIR.translateAll src roots
  let mut ids : Std.HashMap Name FnId := {}
  for n in r.names, i in [0:r.names.size] do ids := ids.insert n i
  let mut program := r.program
  let mut names := r.names
  -- One function per initializer, so that a stack trace names it.
  let mut steps : Array FnId := #[]
  for i in inits do
    let body := runIO r.program ids[i.action]! 0 s!"initializer {i.action}" fun x =>
      match i.result? with
      | some c => .bind (.setConst ids[c]! ⟨x, true⟩) (.ret ⟨0, false⟩)
      | none => .ret ⟨0, false⟩
    steps := steps.push program.size
    program := program.push ⟨0, body⟩
    names := names.push (`init ++ i.action)
  let mut body : Body := .bind (.sys .endInit #[]) <|
    .bind (.lit .unit) <| .bind (.fap ids[main]! #[⟨0, true⟩, ⟨steps.size + 2, false⟩]) <|
      .ret ⟨steps.size + 3, true⟩
  for s in steps.reverse do body := .bind (.fap s #[]) body
  let start := program.size
  return { program := program.push ⟨1, body⟩, names := names.push `start, missing := r.missing, start }

end LeanMachine.Load
