import LeanMachine.FromIR
import LeanMachine.Run

/-!
# Whole Lean programs

Builds one program from everything a set of Lean modules contains, starting with
what their initializers do.
-/

namespace LeanMachine.Load

open Lean
open LeanMachine.Core (Program Fn Body Var FnId Val)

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

/-- The position of the module that has the code of each function. -/
def modulesOf (env : Environment) : Std.HashMap Name Nat := Id.run do
  let mut out := {}
  for i in [0:env.header.moduleNames.size] do
    for d in (IR.declMapExt.getModuleEntries env i : Array IR.Decl) do out := out.insert d.name i
    for d in (IR.declMapExt.getModuleIREntries env i : Array IR.Decl) do out := out.insert d.name i
  return out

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
  /-- The functions asked for, with their number of parameters. One without parameters is
  given as a function of the unit value. -/
  table : Array (Name × Nat × FnId)

/-- The names of all code in the given modules. -/
def codeOf (env : Environment) (modules : Array Name) : Array Name := Id.run do
  let mut out := #[]
  for m in modules do
    if let some i := env.getModuleIdx? m then
      for d in (IR.declMapExt.getModuleEntries env i : Array IR.Decl) do out := out.push d.name
      for d in (IR.declMapExt.getModuleIREntries env i : Array IR.Decl) do out := out.push d.name
  return out

/-- Run an `IO` action and continue with its result, or trap if it fails. The result is the
binding at `depth + 1` or `depth + 2`, depending on how the action was compiled. -/
def runIO (program : Program) (id : FnId) (depth : Nat) (what : String) (k : Nat → Body) : Body :=
  let finish (r : Nat) : Body :=
    .case r [(0, .bind (.proj 0 ⟨r, true⟩) (k (r + 1)))] (some (.missing s!"{what} failed"))
  .bind (.lit .unit) <|
    if (program[id]?.map (·.arity)).getD 1 = 0 then
      .bind (.const id) <| .bind (.ap ⟨depth + 1, true⟩ #[⟨depth, false⟩]) (finish (depth + 2))
    else .bind (.fap id #[⟨depth, false⟩]) (finish (depth + 1))

/-- A program that runs all initializers and then `main`, an `IO` action on `args` arguments.
It also has the functions in `table`. -/
def build (env : Environment) (main : Name) (first : Name := .anonymous) (args : Nat := 1)
    (table : Array Name := #[]) : Built := Id.run do
  let src := sourceOf env
  let inits := initializers env first
  let mut roots := #[main]
  for i in inits do
    roots := roots.push i.action
    if let some r := i.result? then roots := roots.push r
  let isBoxed : Name → Bool
    | .str _ "_boxed" => true
    | _ => false
  let table := table.filter (!isBoxed ·)
  roots := roots ++ table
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
  -- In stages, because a compiler can take very long for a function of ten thousand steps.
  let mut stages : Array FnId := #[]
  for k in [0:(steps.size + 99) / 100] do
    let these := steps.extract (100 * k) (100 * k + 100)
    stages := stages.push program.size
    program := program.push ⟨0, these.foldr (fun s b => .bind (.fap s #[]) b) (.bind (.lit .unit) (.ret ⟨these.size, true⟩))⟩
    names := names.push (`stage ++ .num .anonymous k)
  let mut body : Body := .bind (.sys .endInit #[]) <|
    .bind (.lit .unit) <|
      .bind (.fap ids[main]! ((Array.range args).map (⟨·, true⟩) |>.push ⟨args + stages.size + 1, false⟩)) <|
      .ret ⟨args + stages.size + 2, true⟩
  for s in stages.reverse do body := .bind (.fap s #[]) body
  let start := program.size
  program := program.push ⟨args, body⟩
  names := names.push `start
  let mut entries := #[]
  let mut seen : NameSet := {}
  for n in table do
    if seen.contains n then continue
    seen := seen.insert n
    let id := ids[n]!
    let arity := (program[id]?.map (·.arity)).getD 0
    if arity = 0 then
      entries := entries.push (n, 0, program.size)
      program := program.push ⟨1, .bind (.const id) (.ret ⟨1, true⟩)⟩
      names := names.push (n ++ `value)
    else entries := entries.push (n, arity, id)
  return { program, names, missing := r.missing, start, table := entries }

/-- A program that prints what `main`, a function from strings to strings, makes of its input. It
has only the code that this needs, with the initializers of the constants it uses. -/
def buildPure (env : Environment) (main : Name) : Built × FromIR.Source := Id.run do
  let src := sourceOf env
  let all := initializers env .anonymous
  let mut inits := #[]
  let mut r := FromIR.translateAll src #[main]
  repeat
    let names : NameSet := r.names.foldl (·.insert ·) {}
    let more := all.filter fun i => (i.result?.map names.contains).getD false
    if more.size = inits.size then break
    inits := more
    r := FromIR.translateAll src (#[main] ++ more.map (·.action))
  let mut body : Nat → Body := fun depth =>
    .bind (.fap 0 #[⟨0, true⟩]) <| .bind (.sys .output #[⟨depth, true⟩]) <| .bind (.lit .unit) <|
      .ret ⟨depth + 2, true⟩
  for i in inits.reverse do
    let some c := i.result?.bind (r.names.idxOf? ·) | continue
    let some a := r.names.idxOf? i.action | continue
    let rest := body
    body := fun depth => runIO r.program a depth s!"initializer {i.action}" fun x =>
      .bind (.setConst c ⟨x, true⟩) (rest (x + 2))
  let start := r.program.size
  return ({ program := r.program.push ⟨1, body 1⟩, names := r.names.push `start, missing := r.missing,
            start, table := #[] }, src)

/-- A name as a value. Names share their prefixes, and get allocation numbers after `ids`. -/
partial def nameVal (n : Name) : StateM (Std.HashMap Name Val × Nat) Val := do
  if let some v := (← get).1[n]? then return v
  let make (tag : Nat) (p : Name) (x : Val) : StateM (Std.HashMap Name Val × Nat) Val := do
    let p ← nameVal p
    let hash := n.hash
    let bytes := (Array.range 8).map fun i => (hash >>> (8 * i).toUInt64).toUInt8
    modifyGet fun (m, ids) =>
      let v := .ctor tag #[p, x] ⟨bytes⟩ (ids + 1)
      (v, m.insert n v, ids + 1)
  match n with
  | .anonymous => return .ctor 0 #[]
  | .str p s => make 1 p (.str s)
  | .num p i => make 2 p (.nat i)

/-- The table that `Eval.builtinsRef` holds. -/
def tableVal (table : Array (Name × Nat × FnId)) (ids : Nat) : Val × Nat := Id.run do
  let size := table.size + 1
  let mut buckets : Array (Array Val) := .replicate size #[]
  let mut state := ({}, ids)
  for (n, arity, id) in table do
    let (v, state') := (nameVal n).run state
    state := state'
    buckets := buckets.modify (n.hash.toNat % size) (·.push (.ctor 0 #[v, .nat arity, .clo id #[]]))
  return (.array (buckets.map .array), state.2)

end LeanMachine.Load
