import Lean4Lean.Environment
import LeanMachine.Kernel

/-!
# The machine's kernel and Lean's own

Gives copies of the declarations of some modules to both, and compares what they say and what they
add. Can also make the declarations wrong first. Run it with `lean-machine-dev kernel`. Also makes the
definition of `casesOn` again for all of Lean's inductive types.
-/

namespace LeanMachine.KernelTest

open Lean

/-- The names of the copies start with this. -/
def pre := `_t
/-- `e` with other names for these constants. -/
partial def ren (names : List Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => if names.contains n then some (.const (pre ++ n) us) else none
    | .proj n i b => if names.contains n then some (.proj (pre ++ n) i (ren names b)) else none
    | _ => none
/-- A copy of the declaration that a constant came from. -/
def declOf (env : Environment) (c : ConstantInfo) : Option (Name × Declaration) := do
  match c with
  | .defnInfo v =>
    if v.safety == .partial then none
    let r := ren [v.name]
    return (v.name, .defnDecl { v with name := pre ++ v.name, type := r v.type, value := r v.value })
  | .thmInfo v => return (v.name, .thmDecl { v with name := pre ++ v.name })
  | .opaqueInfo v => if v.isUnsafe then none else return (v.name, .opaqueDecl { v with name := pre ++ v.name })
  | .axiomInfo v => return (v.name, .axiomDecl { v with name := pre ++ v.name })
  | .inductInfo v =>
    if v.all.head? != some v.name then none
    let names := v.all ++ (v.all.filterMap fun n => match env.find? n with | some (.inductInfo w) => some w.ctors | _ => none).flatten
    let r := ren names
    let types ← v.all.mapM fun n => do
      let some (.inductInfo w) := env.find? n | none
      let ctors ← w.ctors.mapM fun c => do return ⟨pre ++ c, r (← env.find? c).type⟩
      return { name := pre ++ n, type := r w.type, ctors : InductiveType }
    return (v.name, .inductDecl v.levelParams v.numParams types v.isUnsafe)
  | _ => none
/-- An error without the terms in it. -/
def kind : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknownConstant {n}" | .alreadyDeclared .. => "alreadyDeclared" | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars .. => "mvars" | .declHasFVars .. => "fvars" | .funExpected .. => "funExpected" | .typeExpected .. => "typeExpected"
  | .letTypeMismatch .. => "letTypeMismatch" | .exprTypeMismatch .. => "exprTypeMismatch" | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj" | .thmTypeIsNotProp .. => "thmTypeIsNotProp" | .other s => s!"other {s}" | .deterministicTimeout => "timeout"
  | .excessiveMemory => "memory" | .deepRecursion => "deep" | .interrupted => "interrupted"
/-- Equality that does not ignore binder names and annotations. -/
def same (a b : ConstantInfo) : Bool :=
  a.type.equal b.type && a.levelParams == b.levelParams && match a, b with
  | .recInfo v, .recInfo w => { v with rules := [], type := w.type } == { w with rules := [] } && v.rules.length == w.rules.length &&
      (v.rules.zip w.rules).all fun (r, s) => r.ctor == s.ctor && r.nfields == s.nfields && r.rhs.equal s.rhs
  | _, _ => a == b
/-- Make a wrong declaration, if possible. -/
def spoil (k : Nat) : Declaration → Option Declaration
  | .thmDecl v => match k % 3, v.value with
    | 0, .lam _ _ b _ => some (.thmDecl { v with value := b.instantiate1 (mkConst ``True.intro) })
    | 1, .app f _ => some (.thmDecl { v with value := .app f (mkConst ``True.intro) })
    | _, e => some (.thmDecl { v with type := mkApp2 (mkConst ``And) v.type v.type, value := e })
  | .defnDecl v => some (.defnDecl { v with value := v.value.replace fun e => match e with | .app (.app f a) b => some (.app (.app f b) a) | _ => none })
  | .inductDecl ls n ts u => match k % 2 with
    | 0 => some (.inductDecl ls (n + 1) ts u)
    | _ => some (.inductDecl ls n (ts.map fun t => { t with type := .forallE `x (mkConst ``Nat) t.type .default }) u)
  | _ => none
@[noinline] def callA (ke : Kernel.Environment) (d : Declaration) : IO (Except Kernel.Exception Kernel.Environment) := do
  return ke.addDeclCore 0 1000 d none
@[noinline] def callB (ke : Kernel.Environment) (d : Declaration) : IO (Except Kernel.Exception Kernel.Environment) := do
  return Lean4Lean.addDecl ke d

/-- What is different, if anything. -/
def differ (d : Declaration) : (a b : Except Kernel.Exception Kernel.Environment) → Option String
  | .ok a, .ok b => (d.getNames ++ d.getNames.map mkRecName).findSome? fun x =>
    match a.find? x, b.find? x with
    | some a, some b => if same a b then none else some s!"another constant {x}"
    | none, none => none
    | _, _ => some s!"only one has {x}"
  | .error a, .error b => if kind a == kind b then none else some s!"{kind a}, here: {kind b}"
  | .ok _, .error b => some s!"only rejected here: {kind b}"
  | .error a, .ok _ => some s!"only rejected by Lean: {kind a}"

/-- Compare the declarations of `modules`, or wrong ones made from them. -/
def compare (env : Environment) (modules : Array Name) (wrong : Bool) : IO Unit := do
  let kenv := env.toKernelEnv
  let mut n := 0
  let mut rejected := 0
  let mut different := 0
  let mut lean := 0
  let mut ours := 0
  for m in modules do
    let some i := env.getModuleIdx? m | throw (.userError s!"no module {m}")
    for c in env.header.moduleData[i]!.constNames do
      let some (name, d) := (kenv.find? c).bind (declOf env) | continue
      let some d := if wrong then spoil n d else some d | continue
      let t0 ← IO.monoNanosNow
      let a ← callA kenv d
      let t1 ← IO.monoNanosNow
      let b ← callB kenv d
      let t2 ← IO.monoNanosNow
      n := n + 1
      lean := lean + (t1 - t0)
      ours := ours + (t2 - t1)
      unless a.isOk do rejected := rejected + 1
      if let some e := differ d a b then
        different := different + 1
        if different < 10 then IO.eprintln s!"{name}: {e}"
  IO.println s!"{n} declarations, {rejected} rejected, {different} different, {ours / 1000000} ms, \
    {lean / 1000000} ms with Lean's kernel"
  if different > 0 || n = 0 then throw (.userError "not the same as Lean's kernel")

/-- Check `casesOn` for every inductive type for which Lean used the recursor. -/
def recheckCases (env : Environment) : IO Unit := do
  let mut n := 0
  for (c, i) in env.constants.toList do
    let .inductInfo _ := i | continue
    let some (.defnInfo w) := env.find? (mkCasesOnName c) | continue
    unless w.value.getLambdaBody.getAppFn.isConstOf (mkRecName c) do continue
    let .ok (.defnDecl d) := Kernel.mkCasesOn env.find? c | throw (.userError s!"casesOn {c}")
    unless d.type.equal w.type && d.value.equal w.value && d.safety == w.safety && d.hints == w.hints do
      throw (.userError s!"another casesOn for {c}")
    n := n + 1
  IO.println s!"{n} definitions of casesOn"
  if n = 0 then throw (.userError "no casesOn")

#eval show CoreM Unit from do recheckCases (← getEnv)

end LeanMachine.KernelTest
