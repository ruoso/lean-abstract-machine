import LeanMachine.Support
import LeanMachine.Prim

/-!
# Comparing terms with a budget, compared with Lean's C++ version

Lean's comparison gives up when its budget runs out, and what it has spent by then depends on how
the terms share their parts. Terms from the library are compared with themselves, with copies that
share nothing, with copies that differ in one place, and with metadata around them, for budgets
from none to plenty. Both versions must give the same answer, unknown included.
-/

namespace LeanMachine.EqTest

open Lean

/-- A copy that shares nothing with `e`, nor within itself. -/
partial def copy (e : Expr) : Expr :=
  match e with
  | .app f a => .app (copy f) (copy a)
  | .lam n d b i => .lam n (copy d) (copy b) i
  | .forallE n d b i => .forallE n (copy d) (copy b) i
  | .letE n t v b nd => .letE n (copy t) (copy v) (copy b) nd
  | .mdata m b => .mdata m (copy b)
  | .proj s i b => .proj s i (copy b)
  | .lit (.strVal s) => .lit (.strVal (String.ofList s.toList))
  | e => e

/-- The same term with its `k`-th leaf, counted from the left, changed. -/
partial def change (k : Nat) (e : Expr) : StateM Nat Expr := do
  match e with
  | .app f a => return .app (← change k f) (← change k a)
  | .lam n d b i => return .lam n (← change k d) (← change k b) i
  | .forallE n d b i => return .forallE n (← change k d) (← change k b) i
  | .letE n t v b nd => return .letE n (← change k t) (← change k v) (← change k b) nd
  | .mdata m b => return .mdata m (← change k b)
  | .proj s i b => return .proj s i (← change k b)
  | e => modifyGet fun i => (if i == k then .bvar 1000 else e, i + 1)

/-- How many nodes `e` has when nothing is shared, up to `limit`. -/
partial def treeSize (e : Expr) (limit : Nat) : Nat :=
  go e 0
where
  go (e : Expr) (n : Nat) : Nat :=
    if n ≥ limit then n else
    match e with
    | .app f a => go a (go f (n + 1))
    | .lam _ d b _ | .forallE _ d b _ => go b (go d (n + 1))
    | .letE _ t v b _ => go b (go v (go t (n + 1)))
    | .mdata _ b | .proj _ _ b => go b (n + 1)
    | _ => n + 1

def annotate (e : Expr) (i : Nat) : Expr :=
  let stx := Syntax.node .none `x #[Syntax.atom .none "a", Syntax.ident .none "b".toRawSubstring `b []]
  let m : KVMap := match i % 6 with
    | 0 => KVMap.empty.insert `s (.ofString "some text")
    | 1 => KVMap.empty.insert `n (.ofNat i) |>.insert `t (.ofSyntax stx)
    | 2 => KVMap.empty.insert `b (.ofBool true) |>.insert `s (.ofString "x")
    -- The same entries as the one before, in the other order, and then other values.
    | 3 => ⟨[(`s, .ofString "x"), (`b, .ofBool true)]⟩
    | 4 => KVMap.empty.insert `b (.ofBool false) |>.insert `s (.ofString "x") |>.insert `k (.ofName `b)
    | _ => ⟨[(`b, .ofBool true), (`s, .ofString "x"), (`b, .ofBool false)]⟩
  .mdata m e

def lbool : LBool → String
  | .true => "true" | .false => "false" | .undef => "unknown"

unsafe def compareAll (env : Environment) (p : Name → Bool) : IO Unit := do
  let budgets : List USize := [0, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 1000, 100000]
  let mut pairs := 0
  let mut undef := 0
  for (n, c) in env.constants.toList do
    unless p n do continue
    let mut i := 0
    for e in c.type :: (c.value? (allowOpaque := true)).toList do
      i := i + 1
      let size := treeSize e 3000
      if size ≥ 3000 || size < 3 then continue
      let k := n.hash.toNat % size
      let changed := (change k (copy e)).run' 0
      let candidates := [(e, e), (e, copy e), (copy e, e), (e, changed), (changed, copy e),
        (annotate e i, annotate (copy e) i), (annotate e i, annotate e (i + 1)),
        (.app e e, .app (copy e) e)]
      for (a, b) in candidates do
        for budget in budgets do
          for binders in [true, false] do
            let lean ← if binders then a.equalBudgeted b budget else a.eqvBudgeted b budget
            let ours ← if binders then Support.exprEqualBudgeted a b budget
              else Support.exprEqvBudgeted a b budget
            pairs := pairs + 1
            if lean == .undef then undef := undef + 1
            unless lean == ours do
              throw (.userError s!"{n}: with budget {budget}, Lean says {lbool lean}, the machine \
                {lbool ours}, comparing{if binders then "" else " without binders"}:\n{a}\nwith\n{b}")
  IO.println s!"{pairs} comparisons, {undef} of them unknown"
  if pairs = 0 || undef = 0 then throw (.userError "nothing compared, or no budget ran out")

#eval show CoreM Unit from do
  unsafe compareAll (← getEnv) fun n => n.hash % 300 == 0

/-! ## The machine's operation `exprEq`

The reference version of the operation, on values laid out as Lean's runtime lays out terms, must
agree with Lean's `Expr.eqv` and `Expr.equal` whenever it gives an answer; it may only say it cannot
tell when metadata differ. Each object's address is its allocation number, so terms that share parts
share them as values too. -/

def bytes8 (n : UInt64) : ByteArray := ⟨(List.range 8).toArray.map fun i => (n >>> (8 * i).toUInt64).toUInt8⟩

unsafe def addr (x : α) : Nat := (ptrAddrUnsafe x).toNat

unsafe def nameVal : Name → Core.Val
  | .anonymous => .nat 0
  | n@(.str p s) => .ctor 1 #[nameVal p, .str s] (bytes8 n.hash) (addr n)
  | n@(.num p i) => .ctor 2 #[nameVal p, .nat i] (bytes8 n.hash) (addr n)

unsafe def levelVal (l : Level) : Core.Val :=
  let d := bytes8 l.data
  match l with
  -- A scalar, as in Lean's runtime and in compiled files, or an object with its data, as the
  -- machine may make it: both, depending on the address.
  | .zero => if addr l % 32 < 16 then .nat 0 else .ctor 0 #[] d (addr l)
  | .succ a => .ctor 1 #[levelVal a] d (addr l)
  | .max a b => .ctor 2 #[levelVal a, levelVal b] d (addr l)
  | .imax a b => .ctor 3 #[levelVal a, levelVal b] d (addr l)
  | .param n => .ctor 4 #[nameVal n] d (addr l)
  | .mvar m => .ctor 5 #[.ctor 0 #[nameVal m.name] .empty (addr m)] d (addr l)

unsafe def listVal (f : α → Core.Val) (xs : List α) : Core.Val :=
  match xs with
  | [] => .nat 0
  | x :: rest => .ctor 1 #[f x, listVal f rest] .empty (addr xs)

unsafe def dataVal : DataValue → Core.Val
  | .ofString s => .ctor 0 #[.str s] .empty 0
  | .ofBool b => .ctor 1 #[] (ByteArray.mk #[if b then 1 else 0]) 0
  | .ofName n => .ctor 2 #[nameVal n] .empty 0
  | .ofNat n => .ctor 3 #[.nat n] .empty 0
  -- Left to Lean's code.
  | .ofInt _ => .ctor 4 #[.nat 0] .empty 0
  | .ofSyntax _ => .ctor 5 #[.nat 0] .empty 0

unsafe def exprVal (e : Expr) : Core.Val :=
  let d := bytes8 e.data
  let bi (i : BinderInfo) : ByteArray := d.push (match i with
    | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3)
  match e with
  | .bvar i => .ctor 0 #[.nat i] d (addr e)
  | .fvar i => .ctor 1 #[.ctor 0 #[nameVal i.name] .empty (addr i)] d (addr e)
  | .mvar i => .ctor 2 #[nameVal i.name] d (addr e)
  | .sort u => .ctor 3 #[levelVal u] d (addr e)
  | .const n us => .ctor 4 #[nameVal n, listVal levelVal us] d (addr e)
  | .app f a => .ctor 5 #[exprVal f, exprVal a] d (addr e)
  | .lam n t b i => .ctor 6 #[nameVal n, exprVal t, exprVal b] (bi i) (addr e)
  | .forallE n t b i => .ctor 7 #[nameVal n, exprVal t, exprVal b] (bi i) (addr e)
  | .letE n t v b nd => .ctor 8 #[nameVal n, exprVal t, exprVal v, exprVal b] (d.push (if nd then 1 else 0)) (addr e)
  | .lit (.natVal n) => .ctor 9 #[.ctor 0 #[.nat n] .empty (addr e)] d (addr e)
  | .lit (.strVal s) => .ctor 9 #[.ctor 1 #[.str s]] d (addr e)
  | .mdata m b => .ctor 10 #[listVal (fun (k, v) => .ctor 0 #[nameVal k, dataVal v] .empty 0) m.entries, exprVal b] d (addr e)
  | .proj s i b => .ctor 11 #[nameVal s, .nat i, exprVal b] d (addr e)

unsafe def compareOperation (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut pairs := 0
  let mut unknown := 0
  for (n, c) in env.constants.toList do
    unless p n do continue
    let mut i := 0
    for e in c.type :: (c.value? (allowOpaque := true)).toList do
      i := i + 1
      let size := treeSize e 3000
      if size ≥ 3000 || size < 3 then continue
      let changed := (change (n.hash.toNat % size) (copy e)).run' 0
      -- Names that differ only in a binder, where `Expr.equal` and `Expr.eqv` disagree.
      let renamed := match e with
        | .forallE m t b bi => some (Expr.forallE (m.appendAfter "'") t b bi)
        | .lam m t b bi => some (.lam m t b (if bi == .default then .implicit else .default))
        | _ => none
      let mut candidates := [(e, e), (e, copy e), (copy e, e), (e, changed), (changed, copy e),
        (annotate e i, annotate (copy e) i), (annotate e i, annotate e (i + 1)),
        (annotate e i, annotate e i), (annotate e 2, annotate e 3), (annotate e 3, annotate e 5),
        (annotate e 5, annotate e 2), (annotate e 4, annotate e 2), (.app e e, .app (copy e) e), (e, .mdata {} e)]
      if let some r := renamed then candidates := (e, r) :: (r, copy e) :: candidates
      for (a, b) in candidates do
        for binders in [true, false] do
          let lean := if binders then a.equal b else a.eqv b
          pairs := pairs + 1
          let support := if binders then Support.exprEqual a b else Support.exprEqv a b
          unless support == lean do
            throw (.userError s!"{n}: Lean says {lean}, the machine's code {support}:\n{a}\nwith\n{b}")
          match Core.exprEq binders (exprVal a) (exprVal b) with
          | some ours =>
            unless ours == lean do
              throw (.userError s!"{n}: Lean says {lean}, the operation {ours}, comparing                {if binders then "" else " without binders"}:\n{a}\nwith\n{b}")
          | none =>
            unknown := unknown + 1
            -- Only syntax in metadata, which `annotate` puts with `i % 6 = 1`.
            unless a.isMData && b.isMData && (i % 6 == 1 || (i + 1) % 6 == 1) do
              throw (.userError s!"{n}: the operation cannot tell, without metadata to compare:\n{a}\nwith\n{b}")
  IO.println s!"{pairs} comparisons, {unknown} of them left to Lean's code"
  if pairs = 0 || unknown = 0 then throw (.userError "nothing compared, or no metadata")

#eval show CoreM Unit from do
  unsafe compareOperation (← getEnv) fun n => n.hash % 300 == 0

/-! ## Sharing

`instantiate`, `abstract` and `replace` of Lean's runtime give a term met twice the same result
object, and Lean's code later compares results by address. The machine's versions must give
results made of as many objects. -/

unsafe def sameSharing (what : String) (n : Name) (a b : Expr) : IO Unit := do
  unless a.equal b do throw (.userError s!"{n}: {what} gives another term")
  let (k, l) := (← a.numObjs, ← b.numObjs)
  unless k == l do throw (.userError s!"{n}: {what} gives {k} objects, but {l} on the machine")

unsafe def compareSharing (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut terms := 0
  for (n, c) in env.constants.toList do
    unless p n do continue
    let some v := c.value? (allowOpaque := true) | continue
    if v.approxDepth > 80 then continue
    let x := Expr.fvar ⟨`x⟩
    let mut e := v
    let mut body := false
    -- Under the binders, where the bound variables are loose.
    while e.isLambda || e.isForall do
      let b := e.bindingBody!
      sameSharing "instantiate1" n (b.instantiate1 x) (Support.instantiate1 b x)
      let arg := Expr.app (.const `f []) (.bvar 0)
      sameSharing "instantiate1 with loose variables" n (b.instantiate1 arg) (Support.instantiate1 b arg)
      e := b
      body := true
    if !body then continue
    let inst := v.instantiate1 x
    sameSharing "abstract" n (inst.abstract #[x]) (Support.abstract inst #[x])
    let f : Expr → Option Expr := fun
      | .const `Nat [] => some (.const `Int [])
      | .sort .zero => some (.sort (.succ .zero))
      | _ => none
    sameSharing "replace" n (v.replace f) (Support.replaceExpr f v)
    terms := terms + 1
  IO.println s!"{terms} terms"
  if terms = 0 then throw (.userError "nothing compared")

#eval show CoreM Unit from do
  unsafe compareSharing (← getEnv) fun n => n.hash % 200 == 0

/-! ## Order

`Expr.lt` and `Expr.quickLt` sort terms, for example the atoms of a sum that `grind` normalizes,
so the order shows in proofs. Lean's runtime compares names component by component from the root,
which is not the order of `Name.lt`. Terms from the library, and constants, free variables and
metavariables named after them, are compared with each other. -/

unsafe def compareOrder (env : Environment) (p : Name → Bool) : IO Unit := do
  let mut terms : Array Expr := #[]
  for (n, c) in env.constants.toList do
    unless p n do continue
    terms := terms.push (.const n []) |>.push (.fvar ⟨n⟩) |>.push (.mvar ⟨n⟩)
    let mut e := c.type
    for _ in [0:3] do
      terms := terms.push e
      e := match e with | .forallE _ d _ _ => d | .app f _ => f | _ => e
  let mut pairs := 0
  for a in terms do
    for b in terms do
      pairs := pairs + 1
      if Support.exprLt a b != a.lt b then
        throw (.userError s!"lt differs on {a} and {b}: Lean {a.lt b}")
      if Support.exprQuickLt a b != a.quickLt b then
        throw (.userError s!"quickLt differs on {a} and {b}: Lean {a.quickLt b}")
  IO.println s!"order: {terms.size} terms, {pairs} pairs, the same as Lean"

#eval show CoreM Unit from do
  unsafe compareOrder (← getEnv) fun n => n.hash % 2000 == 0

end LeanMachine.EqTest
