import Lean

/-!
# Checking what the machine wrote

Reads the format of `Export.lean` and gives each declaration to Lean's own kernel, which
checks it. This runs outside the machine, and does not trust anything the machine did.
What the kernel derives itself, such as recursors, is compared with what was written.
Declarations marked `unsafe` or `partial` prove nothing and are only counted.
-/

namespace LeanMachine.Check

open Lean

structure State where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]
  env : Kernel.Environment
  checked : Nat := 0
  skipped : Nat := 0
  axioms : Array Name := #[]

abbrev M := StateT State (Except String)

def get? [FromJson α] (j : Json) (k : String) : M α := j.getObjValAs? α k

def at_ (xs : Array α) (i : Nat) : M α :=
  match xs[i]? with
  | some x => return x
  | none => throw s!"reference to line {i}, which does not exist yet"

def name (j : Json) (k : String) : M Name := do at_ (← get).names (← get? j k)
def names (j : Json) (k : String) : M (List Name) := do
  (← get? (α := Array Nat) j k).toList.mapM fun i => do at_ (← get).names i
def level (i : Nat) : M Level := do at_ (← get).levels i
def expr (j : Json) (k : String) : M Expr := do at_ (← get).exprs (← get? j k)

def constant (j : Json) : M ConstantVal :=
  return { name := ← name j "name", levelParams := ← names j "levelParams", type := ← expr j "type" }

def readExpr (kind : String) (j : Json) : M Expr := do
  let nat (j : Json) : M Nat := j.getNat?
  let binder : M BinderInfo := do
    match ← get? (α := String) j "binderInfo" with
    | "default" => return .default
    | "implicit" => return .implicit
    | "strictImplicit" => return .strictImplicit
    | "instImplicit" => return .instImplicit
    | s => throw s!"unknown binder kind {s}"
  match kind with
  | "bvar" => return .bvar (← nat j)
  | "natVal" =>
    let some n := (← j.getStr?).toNat? | throw "number expected"
    return .lit (.natVal n)
  | "strVal" => return .lit (.strVal (← j.getStr?))
  | "sort" => return .sort (← level (← nat j))
  | "const" =>
    let us : Array Nat ← get? j "us"
    return .const (← name j "name") (← us.toList.mapM level)
  | "app" => return .app (← expr j "fn") (← expr j "arg")
  | "lam" => return .lam (← name j "name") (← expr j "type") (← expr j "body") (← binder)
  | "forallE" => return .forallE (← name j "name") (← expr j "type") (← expr j "body") (← binder)
  | "letE" =>
    return .letE (← name j "name") (← expr j "type") (← expr j "value") (← expr j "body") (← get? j "nondep")
  | "proj" => return .proj (← name j "typeName") (← get? j "idx") (← expr j "struct")
  | "mdata" => expr j "expr"
  | _ => throw s!"unknown kind of line: {kind}"

def add (n : Name) (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 1000 d none with
  | .ok env => modify fun s => { s with env, checked := s.checked + 1 }
  | .error e => throw s!"{n}: rejected by the kernel{describe e}"
where
  describe : Kernel.Exception → String
    | .unknownConstant _ n => s!": unknown constant {n}"
    | .alreadyDeclared .. => ": already declared"
    | .declTypeMismatch .. => ": the value does not have the stated type"
    | .other s => s!": {s}"
    | _ => ""

def expect (ok : Bool) (n : Name) (what : String) : M Unit :=
  unless ok do throw s!"{n}: {what} is not what the kernel derived"

def kernelConst (n : Name) : M ConstantInfo := do
  let some c := (← get).env.find? n | throw s!"{n}: the kernel derived no such constant"
  return c

/-- Equal terms, without the metadata that was dropped on reading. -/
def sameExpr (a b : Expr) : Bool := strip a == strip b
where strip (e : Expr) : Expr := e.replace fun | .mdata _ b => some (strip' b) | _ => none
      strip' : Expr → Expr | .mdata _ b => strip' b | e => e

def objects (j : Json) (k : String) : M (List Json) := do return (← get? (α := Array Json) j k).toList

def inductive_ (j : Json) : M Unit := do
  let types ← objects j "types"
  let ctors ← objects j "ctors"
  let some first := types.head? | throw "no types"
  let isUnsafe : Bool ← get? first "isUnsafe"
  if isUnsafe then
    modify fun s => { s with skipped := s.skipped + 1 }
    return
  let v ← constant first
  let mut decls := []
  for t in types do
    let c ← constant t
    let mut own := []
    for ctor in ctors do
      if (← name ctor "induct") == c.name then
        let d ← constant ctor
        own := { name := d.name, type := d.type : Constructor } :: own
    decls := { name := c.name, type := c.type, ctors := own.reverse : InductiveType } :: decls
  add v.name (.inductDecl v.levelParams (← get? first "numParams") decls.reverse false)
  for t in types do
    let n ← name t "name"
    let .inductInfo w ← kernelConst n | throw s!"{n}: not an inductive type"
    expect (w.numIndices == (← get? t "numIndices") && w.isRec == (← get? t "isRec")
      && w.all == (← names t "all") && w.ctors == (← names t "ctors")) n "the inductive type"
  for r in ← objects j "recs" do
    let c ← constant r
    let .recInfo w ← kernelConst c.name | throw s!"{c.name}: not a recursor"
    expect (w.levelParams == c.levelParams && sameExpr w.type c.type) c.name "the recursor's type"
    expect (w.k == (← get? r "k") && w.numMotives == (← get? r "numMotives")
      && w.numMinors == (← get? r "numMinors")) c.name "the recursor"
    let rules ← objects r "rules"
    expect (rules.length == w.rules.length) c.name "the number of rules"
    for rule in rules, s in w.rules do
      expect (s.ctor == (← name rule "ctor") && s.nfields == (← get? rule "nfields")
        && sameExpr s.rhs (← expr rule "rhs")) c.name "a rule"

def declaration (kind : String) (j : Json) : M Unit := do
  let skip : M Unit := modify fun s => { s with skipped := s.skipped + 1 }
  match kind with
  | "axiom" =>
    let v ← constant j
    if ← get? (α := Bool) j "isUnsafe" then skip
    else
      add v.name (.axiomDecl { toConstantVal := v, isUnsafe := false })
      modify fun s => { s with axioms := s.axioms.push v.name }
  | "thm" =>
    let v ← constant j
    add v.name (.thmDecl { toConstantVal := v, value := ← expr j "value" })
  | "def" =>
    let v ← constant j
    if (← get? (α := String) j "safety") != "safe" then skip
    else
      let hints ← match ← get? (α := Json) j "hints" with
        | .str "opaque" => pure .opaque
        | .str "abbrev" => pure .abbrev
        | h => do
          let n : Nat ← get? h "regular"
          pure (.regular n.toUInt32)
      add v.name (.defnDecl { toConstantVal := v, value := ← expr j "value", hints, safety := .safe })
  | "opaque" =>
    let v ← constant j
    if ← get? (α := Bool) j "isUnsafe" then skip
    else add v.name (.opaqueDecl { toConstantVal := v, value := ← expr j "value", isUnsafe := false })
  | "quot" =>
    let v ← constant j
    if v.name == ``Quot then add v.name .quotDecl
    expect (sameExpr (← kernelConst v.name).type v.type) v.name "the type"
  | "inductive" => inductive_ j
  | _ => throw s!"unknown kind of line: {kind}"

def line (s : String) : M Unit := do
  let j ← Json.parse s
  let .obj fields := j | throw "object expected"
  let next (key : String) (size : Nat) : M Unit := do
    let i : Nat ← get? j key
    unless i == size do throw s!"number {i} is out of order"
  for (kind, body) in fields.toList do
    match kind with
    | "in" | "il" | "ie" | "meta" => pure ()
    | "str" =>
      next "in" (← get).names.size
      let n := Name.str (← name body "pre") (← get? body "str")
      modify fun s => { s with names := s.names.push n }
    | "num" =>
      next "in" (← get).names.size
      let n := Name.num (← name body "pre") (← get? body "i")
      modify fun s => { s with names := s.names.push n }
    | "succ" | "max" | "imax" | "param" =>
      next "il" (← get).levels.size
      let two : M (Level × Level) := do
        let #[a, b] : Array Nat ← fromJson? body | throw "two levels expected"
        return (← level a, ← level b)
      let u ← match kind with
        | "succ" => do pure (.succ (← level (← body.getNat?)))
        | "param" => do pure (.param (← at_ (← get).names (← body.getNat?)))
        | "max" => do let (a, b) ← two; pure (.max a b)
        | _ => do let (a, b) ← two; pure (.imax a b)
      modify fun s => { s with levels := s.levels.push u }
    | _ =>
      if (j.getObjVal? "ie").isOk then
        next "ie" (← get).exprs.size
        let e ← readExpr kind body
        modify fun s => { s with exprs := s.exprs.push e }
      else declaration kind body

/-- Check a whole file, which may use what `imports` declare. Answers how many declarations were checked and skipped, and the axioms.
The compiler's messages come first: the export starts at its `meta` line. -/
def check (input : String) (imports : Array Name := #[]) : IO State := do
  let env ← if imports.isEmpty then mkEmptyEnvironment
    else importModules (leakEnv := true) (imports.map ({ module := · })) {}
  let mut s : State := { env := env.toKernelEnv }
  let mut i := 0
  let mut started := false
  for l in input.splitOn "\n" do
    i := i + 1
    if !started then
      if l.startsWith "{\"meta\":" then started := true else continue
    if l.isEmpty then continue
    match (line l).run s with
    | .ok (_, s') => s := s'
    | .error e => throw (.userError s!"line {i}: {e}")
  if s.checked = 0 then throw (.userError "nothing to check")
  return s

end LeanMachine.Check
