import Lean

/-!
# Writing an environment for proof checkers

The line format is the one `lean4export` writes (version 3.1), with metadata kept.
Every term gets a number the first time it is needed. Constants come after the
constants they use. Those marked `unsafe` or `partial`, which checkers do not accept,
come last; the others never refer to them.
-/

namespace LeanMachine.Export

open Lean

structure State where
  names : Std.HashMap Name Nat := {(.anonymous, 0)}
  levels : Std.HashMap Level Nat := {(.zero, 0)}
  /-- Terms that differ in binder names are different here. -/
  exprs : Std.HashMap ExprStructEq Nat := {}
  done : NameSet := {}

structure Ctx where
  constants : NameMap ConstantInfo
  /-- Whether a constant comes from another module, and is left out. -/
  imported : Name → Bool
  /-- The recursors of each inductive type's declaration, by the type's name. -/
  recursors : NameMap (List RecursorVal)

abbrev M := ReaderT Ctx <| StateT State IO

def quoted (s : String) : String := (Json.str s).compress

def list (xs : List Nat) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

/-- Keys are in alphabetic order. -/
def object (fields : List (String × String)) : String :=
  "{" ++ ",".intercalate (fields.map fun (k, v) => s!"\"{k}\":{v}") ++ "}"

def name (n : Name) : M Nat := do
  if let some i := (← get).names[n]? then return i
  let add (line : Nat → String) : M Nat := do
    let i := (← get).names.size
    IO.println (line i)
    modify fun s => { s with names := s.names.insert n i }
    return i
  match n with
  | .anonymous => return 0
  | .str p s =>
    let p ← name p
    add fun i => s!"\{\"in\":{i},\"str\":\{\"pre\":{p},\"str\":{quoted s}}}"
  | .num p k =>
    let p ← name p
    add fun i => s!"\{\"in\":{i},\"num\":\{\"i\":{k},\"pre\":{p}}}"

def level (u : Level) : M Nat := do
  if let some i := (← get).levels[u]? then return i
  let body ← match u with
    | .succ u => return ← add u s!"\"succ\":{← level u}"
    | .max a b => pure s!"\"max\":[{← level a},{← level b}]"
    | .imax a b => pure s!"\"imax\":[{← level a},{← level b}]"
    | .param n => pure s!"\"param\":{← name n}"
    | .zero => return 0
    | .mvar _ => throw (.userError "cannot export metavariables")
  add u body
where
  add (_ : Level) (body : String) : M Nat := do
    let i := (← get).levels.size
    IO.println s!"\{\"il\":{i},{body}}"
    modify fun s => { s with levels := s.levels.insert u i }
    return i

def binder : BinderInfo → String
  | .default => "\"default\""
  | .implicit => "\"implicit\""
  | .strictImplicit => "\"strictImplicit\""
  | .instImplicit => "\"instImplicit\""

partial def expr (e : Expr) : M Nat := do
  if let some i := (← get).exprs[(⟨e⟩ : ExprStructEq)]? then return i
  let (key, body) ← match e with
    | .bvar i => pure ("bvar", toString i)
    | .lit (.natVal n) => pure ("natVal", s!"\"{n}\"")
    | .lit (.strVal s) => pure ("strVal", quoted s)
    | .sort u => pure ("sort", toString (← level u))
    | .const n us => pure ("const", object [("name", toString (← name n)), ("us", list (← us.mapM level))])
    | .app f a =>
      let f ← expr f
      pure ("app", s!"\{\"arg\":{← expr a},\"fn\":{f}}")
    | .lam n t b i => pure ("lam", ← binding n t b i)
    | .forallE n t b i => pure ("forallE", ← binding n t b i)
    | .letE n t v b nondep => do
      let n ← name n
      let t ← expr t
      let v ← expr v
      pure ("letE", object [("body", toString (← expr b)), ("name", toString n),
        ("nondep", toString nondep), ("type", toString t), ("value", toString v)])
    | .proj s i e =>
      let s ← name s
      pure ("proj", object [("idx", toString i), ("struct", toString (← expr e)), ("typeName", toString s)])
    | .mdata d e =>
      let data := object (d.entries.map fun (k, v) => (k.toString, quoted (reprStr v)))
      pure ("mdata", object [("data", data), ("expr", toString (← expr e))])
    | .fvar _ | .mvar _ => throw (.userError "cannot export free variables or metavariables")
  let i := (← get).exprs.size
  IO.println <| if key < "ie" then s!"\{\"{key}\":{body},\"ie\":{i}}" else s!"\{\"ie\":{i},\"{key}\":{body}}"
  modify fun s => { s with exprs := s.exprs.insert ⟨e⟩ i }
  return i
where
  binding (n : Name) (t b : Expr) (i : BinderInfo) : M String := do
    let n ← name n
    let t ← expr t
    return object [("binderInfo", binder i), ("body", toString (← expr b)),
      ("name", toString n), ("type", toString t)]

abbrev Fields := List (String × String)

def names (ns : List Name) : M String := return list (← ns.mapM name)

def put (kind : String) (body : String) : M Unit := IO.println s!"\{\"{kind}\":{body}}"

/-- What all constants have, around the fields `a` before and `b` after it. -/
def record (v : ConstantVal) (a : Fields := []) (b : Fields := []) : M String := do
  let n ← name v.name
  let ps ← names v.levelParams
  let t ← expr v.type
  let all := a ++ [("levelParams", ps), ("name", toString n)] ++ b ++ [("type", toString t)]
  return object (all.toArray.qsort fun x y => x.1 < y.1).toList

def recursor (v : RecursorVal) : M String := do
  let mut rules := []
  for r in v.rules do
    rules := object [("ctor", toString (← name r.ctor)), ("nfields", toString r.nfields),
      ("rhs", toString (← expr r.rhs))] :: rules
  record v.toConstantVal [("all", ← names v.all), ("isUnsafe", toString v.isUnsafe), ("k", toString v.k),
    ("numIndices", toString v.numIndices), ("numMinors", toString v.numMinors),
    ("numMotives", toString v.numMotives), ("numParams", toString v.numParams),
    ("rules", "[" ++ ",".intercalate rules.reverse ++ "]")]

def safety : DefinitionSafety → String
  | .unsafe => "\"unsafe\""
  | .safe => "\"safe\""
  | .partial => "\"partial\""

def hints : ReducibilityHints → String
  | .opaque => "\"opaque\""
  | .abbrev => "\"abbrev\""
  | .regular n => s!"\{\"regular\":{n}}"

partial def constant (n : Name) : M Unit := do
  if (← get).done.contains n then return
  let some c := (← read).constants.find? n | if (← read).imported n then return else throw (.userError s!"unknown constant {n}")
  modify fun s => { s with done := s.done.insert n }
  for d in c.type.getUsedConstants do constant d
  if let some v := c.value? (allowOpaque := true) then
    for d in v.getUsedConstants do constant d
  match c with
  | .axiomInfo v => put "axiom" (← record v.toConstantVal [("isUnsafe", toString v.isUnsafe)])
  | .defnInfo v =>
    put "def" (← record v.toConstantVal [("all", ← names v.all), ("hints", hints v.hints),
      ("safety", safety v.safety), ("value", toString (← expr v.value))])
  | .thmInfo v =>
    put "thm" (← record v.toConstantVal [("all", ← names v.all), ("value", toString (← expr v.value))])
  | .opaqueInfo v =>
    put "opaque" (← record v.toConstantVal [("all", ← names v.all), ("isUnsafe", toString v.isUnsafe),
      ("value", toString (← expr v.value))])
  | .quotInfo _ =>
    -- A checker adds all of them at once, and needs `Eq` for that.
    let all := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    modify fun s => { s with done := all.foldl (·.insert ·) s.done }
    constant ``Eq
    for q in all do
      let some (.quotInfo v) := (← read).constants.find? q | throw (.userError s!"unknown constant {q}")
      let kind := match v.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
      put "quot" (← record v.toConstantVal [("kind", quoted kind)])
  | .ctorInfo v => constant v.induct
  | .recInfo v => constant v.all.head!
  | .inductInfo v =>
    let recs := (← read).recursors.getD v.all.head! []
    let ctx ← read
    let types := v.all.filterMap fun n => match ctx.constants.find? n with
      | some (.inductInfo v) => some v | _ => none
    let ctors := types.flatMap fun v => v.ctors.filterMap fun n => match ctx.constants.find? n with
      | some (.ctorInfo v) => some v | _ => none
    let own := v.all ++ ctors.map (·.name) ++ recs.map (·.name)
    modify fun s => { s with done := own.foldl (·.insert ·) s.done }
    let terms := types.map (·.type) ++ ctors.map (·.type) ++ recs.map (·.type) ++
      recs.flatMap (·.rules.map (·.rhs))
    for t in terms do
      for d in t.getUsedConstants do constant d
    let types ← types.mapM fun v => do
      record v.toConstantVal [("all", ← names v.all), ("ctors", ← names v.ctors),
        ("isRec", toString v.isRec), ("isReflexive", toString v.isReflexive),
        ("isUnsafe", toString v.isUnsafe), ("numIndices", toString v.numIndices),
        ("numNested", toString v.numNested), ("numParams", toString v.numParams)]
    let ctors ← ctors.mapM fun v => do
      record v.toConstantVal [("cidx", toString v.cidx), ("induct", toString (← name v.induct)),
        ("isUnsafe", toString v.isUnsafe), ("numFields", toString v.numFields),
        ("numParams", toString v.numParams)]
    let recs ← recs.mapM recursor
    let all (xs : List String) : String := "[" ++ ",".intercalate xs ++ "]"
    put "inductive" (object [("ctors", all ctors), ("recs", all recs), ("types", all types)])

/-- Write these constants. They must include all that they use, except what is imported. -/
def export_ (constants : List ConstantInfo) (imported : Name → Bool := fun _ => false) : IO Unit := do
  let table : NameMap ConstantInfo := constants.foldl (fun m c => m.insert c.name c) {}
  let mut recursors : NameMap (List RecursorVal) := {}
  for (_, c) in table do
    if let .recInfo v := c then
      let k := v.all.head!
      recursors := recursors.insert k (recursors.getD k [] ++ [v])
  IO.println <| object [("meta", object [
    ("exporter", object [("name", quoted "lean-abstract-machine"), ("version", quoted "0.1.0")]),
    ("format", object [("version", quoted "3.1.0")]),
    ("lean", object [("version", quoted Lean.versionStringCore)])])]
  let go : M Unit := do
    for (n, c) in table do
      unless c.isUnsafe || c.isPartial do constant n
    for (n, _) in table do constant n
  (go.run { constants := table, recursors, imported }).run' {}

end LeanMachine.Export
