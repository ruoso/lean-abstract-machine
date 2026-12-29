import LeanMachine.Kernel
import Lean4Lean.Environment
import LeanMachine.InstantiateMVars
import LeanMachine.Files
import LeanMachine.Proofs

/-!
# Lean replacements for C functions

Lean implements these in C++. Here they are ordinary Lean code, which the machine
runs like any other, so they need not be trusted. `Links.lean` says which C function
each one replaces. Their parameters match, apart from types and proofs.
-/

namespace LeanMachine.Support

open Lean

/-! ## The machine's answers about its surroundings

These are fixed, so that a run cannot depend on where it happens. -/

def yes (_ : Unit) : Bool := true
def no (_ : Unit) : Bool := false
def zero (_ : Unit) : Nat := 0
def emptyString (_ : Unit) : String := ""
def numBits (_ : Unit) : { n : Nat // n = 32 ∨ n = 64 } := ⟨64, .inr rfl⟩
def target (_ : Unit) : String := "lean-abstract-machine"
def versionMajor (_ : Unit) : Nat := 4
def versionMinor (_ : Unit) : Nat := 37
def versionPatch (_ : Unit) : Nat := 0
def versionDesc (_ : Unit) : String := "rc1"
def closureMaxArgs (_ : Unit) : Nat := 16
def maxCtorFields (_ : Unit) : Nat := 256
def maxCtorScalars (_ : Unit) : Nat := 1024
def usizeSize (_ : Unit) : Nat := 8
def maxCtorTag (_ : Unit) : Nat := 244
def concurrency (_ : Unit) : UInt32 := 1

def ioZero : BaseIO Nat := return 0
def ignoreNat (_ : Nat) : BaseIO Unit := return
def noEnv (_ : @& String) : BaseIO (Option String) := return none
def samePath (p : String) : IO String := return p
def randomBytes (n : USize) : IO ByteArray := return ⟨.replicate n.toNat 0⟩
def appPath : IO String := return "lean"
def now : IO (Int × Int) := return (0, 0)

def notAvailable : IO α := throw (.userError "not available in the abstract machine")
def noFile (p : @& String) : IO Unit := throw (.noFileOrDirectory p 2 "no files in the abstract machine")
def noRemove (p : @& String) : IO Unit := noFile p
def noTemp : IO Unit := notAvailable

/-! ## Streams -/

@[extern "lean_machine_output"]
opaque output (s : @& String) : BaseIO Unit

def machineStream : IO.FS.Stream where
  flush := return
  read _ := return .empty
  write b := output (String.fromUTF8! b)
  getLine := return ""
  putStr s := output s
  isTty := return false

/-- As in Lean, each thread has its own streams. The maps only have the threads that
changed theirs. -/
abbrev Streams := Std.HashMap UInt64 IO.FS.Stream

initialize stdinRef : IO.Ref Streams ← IO.mkRef {}
initialize stdoutRef : IO.Ref Streams ← IO.mkRef {}
initialize stderrRef : IO.Ref Streams ← IO.mkRef {}

def getStream (r : IO.Ref Streams) : BaseIO IO.FS.Stream := do
  return (← r.get).getD (← IO.getTID) machineStream

unsafe def setStream (r : IO.Ref Streams) (s : IO.FS.Stream) : BaseIO IO.FS.Stream := do
  let old ← getStream r
  let id ← IO.getTID
  r.modify fun m => if ptrEq s machineStream then m.erase id else m.insert id s
  return old

def getStdin : BaseIO IO.FS.Stream := getStream stdinRef
def getStdout : BaseIO IO.FS.Stream := getStream stdoutRef
def getStderr : BaseIO IO.FS.Stream := getStream stderrRef
unsafe def setStdin (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stdinRef s
unsafe def setStdout (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stdoutRef s
unsafe def setStderr (s : IO.FS.Stream) : BaseIO IO.FS.Stream := setStream stderrRef s

/-! ## Tasks -/

/-- The first task in the list that has finished, or failing that the first task. -/
def waitAny {α : Type} (tasks : @& List (Task α)) (_h : tasks.length > 0) : BaseIO α :=
  go tasks
where
  go : List (Task α) → BaseIO α
    | [] => match tasks, _h with | t :: _, _ => IO.wait t
    | t :: ts => do if (← IO.getTaskState t) matches .finished then IO.wait t else go ts

/-- A lock is a reference whose value the holder has taken, so others wait for it. If only one
thread runs at a time, its holder waits for something else, and taking it again traps. -/
def mutexNew : BaseIO (IO.Ref Bool) := IO.mkRef false
unsafe def mutexLock (m : @& IO.Ref Bool) : BaseIO Unit := do
  if ← m.take then panic! "not a lock"
/-- Puts the value back. `set` would not do: it swaps, and a swap waits for the value to be there. -/
unsafe def mutexUnlock (m : @& IO.Ref Bool) : BaseIO Unit := ST.Prim.Ref.put m false

unsafe def getOrBlock {α : Type} [Nonempty α] (o : Option α) : α :=
  match o with
  | some a => a
  | none => have : Inhabited α := ⟨unsafeCast ()⟩; panic! "promise dropped"

/-! ## Debugging and the runtime -/

def trace {α : Type} (_ : String) (f : Unit → α) : α := f ()
def sleep {α : Type} (_ : UInt32) (f : Unit → α) : α := f ()
def profile {α : Type} (_ : @& String) (_ : @& Options) (f : Unit → α) (_ : Name) : α := f ()
def forget {α : Type} (_ : α) : BaseIO Unit := return
def deepCopy {α : Type} (a : @& α) : IO α := return a
def noModule (_ : @& Name) : BaseIO Unit := return

unsafe def shareCommon {σ : Type} {α : Type} (_ : @& Unit) (s : σ) (a : α) : α × σ := (a, s)
def shareEq (_ _ : @& Unit) : Bool := false
def shareHash (_ : @& Unit) : UInt64 := 0

/-! ## Constants of imported modules

Lean caches these lookups for the whole process, by the address of the constants and the name
(`const_cache.cpp`), as a search in the imported constants compares many names. So does the
machine, in its table for the run (`cacheFind`, `cacheAdd`): an address names the same object for
the whole run, as allocation numbers are not given twice, so no object needs to be kept for it.
Two threads that look up the same name at the same time may both search. The tables that Lean
would give an environment of its own (`cacheNew`) are not needed. -/

def cacheNew : BaseIO Unit := return

@[extern "lean_imported_consts_find_entry_core"]
opaque findEntryCore (t : Unit) (n : Name) : Option (Unit × Nat)
@[extern "lean_imported_extra_consts_find_entry_core"]
opaque findExtraEntryCore (t : Unit) (n : Name) : Option (Unit × Nat)

@[extern "lean_machine_cache_find"]
opaque cacheFind (k : UInt64) (n : @& Name) : Option (Option (Unit × Nat))
@[extern "lean_machine_cache_add"]
opaque cacheAdd (k : UInt64) (n : Name) (v : Option (Unit × Nat)) : BaseIO Unit

unsafe def cachedImpl (extra : Bool) (t : @& Unit) (n : @& Name) : Option (Unit × Nat) :=
  let k := (ptrAddrUnsafe t).toUInt64 * 2 + extra.toUInt64
  match cacheFind k n with
  | some r => r
  | none => unsafeBaseIO do
    let r := if extra then findExtraEntryCore t n else findEntryCore t n
    cacheAdd k n r
    return r

@[implemented_by cachedImpl]
opaque cached (extra : Bool) (t : @& Unit) (n : @& Name) : Option (Unit × Nat)

def findEntry (_ : @& Unit) (t : @& Unit) (n : @& Name) : Option (Unit × Nat) := cached false t n
def findModIdx (_ : @& Unit) (t : @& Unit) (n : @& Name) : Nat :=
  match cached false t n with | some (_, i) => i + 1 | none => 0
def findExtraModIdx (_ : @& Unit) (t : @& Unit) (n : @& Name) : Nat :=
  match cached true t n with | some (_, i) => i + 1 | none => 0

/-! ## Data stored in expressions and levels -/

/-- As Lean's runtime does it: the number if it fits in 64 bits, else its 64-bit digits mixed in order,
from the lowest. -/
def natHash (n : @& Nat) : UInt64 := Id.run do
  let mut h : UInt64 := (n % 2 ^ 64).toUInt64
  let mut m := n >>> 64
  while m > 0 do
    h := mixHash h (m % 2 ^ 64).toUInt64
    m := m >>> 64
  return h

def levelMkData (h : UInt64) (depth : Nat) (hasMVar hasParam : Bool) : UInt64 :=
  if depth > 16777215 then panic! "universe level depth is too big"
  else (h &&& (0xffffffff : UInt64)) ||| (hasMVar.toUInt64 <<< 32) ||| (hasParam.toUInt64 <<< 33) |||
    (depth.toUInt64 <<< 40)

def exprMkData (h : UInt32) (range : Nat) (depth : UInt32)
    (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : UInt64 :=
  if range > 1048575 then panic! "too many bound variables"
  else
    let depth := if depth > 255 then 255 else depth
    h.toUInt64 ||| (depth.toUInt64 <<< 32) ||| (hasFVar.toUInt64 <<< 40) |||
      (hasExprMVar.toUInt64 <<< 41) ||| (hasLevelMVar.toUInt64 <<< 42) |||
      (hasLevelParam.toUInt64 <<< 43) ||| (range.toUInt64 <<< 44)

def exprMkAppData (f a : UInt64) : UInt64 :=
  let df := (f >>> 32) &&& 255
  let da := (a >>> 32) &&& 255
  let d := (if df < da then da else df) + 1
  let d := if d > 255 then 255 else d
  let rf := f >>> 44
  let ra := a >>> 44
  let r := if rf < ra then ra else rf
  ((f ||| a) &&& ((15 : UInt64) <<< 40)) ||| (mixHash32 f.toUInt32 a.toUInt32).toUInt64 ||| (d <<< 32) |||
    (r <<< 44)

/-! ## Comparing levels and expressions -/

unsafe def levelEq (a b : @& Level) : Bool :=
  if ptrEq a b then true
  else if a.data != b.data then false
  else match a, b with
    | .zero, .zero => true
    | .succ a, .succ b => levelEq a b
    | .max a b, .max c d | .imax a b, .imax c d => levelEq a c && levelEq b d
    | .param a, .param b => a == b
    | .mvar a, .mvar b => a.name == b.name
    | _, _ => false

unsafe def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Below this depth a term is small enough to visit again instead of remembering. Only for
comparing and searching, whose answers do not depend on what is remembered. -/
def shallow : UInt32 := 6

abbrev PairSet := Std.HashSet (USize × USize)

unsafe def exprEqAux (binders : Bool) (a b : Expr) : StateM PairSet Bool := do
  if ptrEq a b then return true
  if a.data != b.data then return false
  if a.approxDepth ≥ shallow then
    let k := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if (← get).contains k then return true
    modify (·.insert k)
  match a, b with
  | .bvar i, .bvar j => return i == j
  | .fvar i, .fvar j => return i.name == j.name
  | .mvar i, .mvar j => return i.name == j.name
  | .sort u, .sort v => return levelEq u v
  | .lit l, .lit m => return l == m
  | .const n us, .const m vs => return n == m && levelsEq us vs
  | .app f x, .app g y => exprEqAux binders x y <&&> exprEqAux binders f g
  | .lam n d b i, .lam n' d' b' i' | .forallE n d b i, .forallE n' d' b' i' =>
    if binders && (n != n' || i != i') then return false
    exprEqAux binders d d' <&&> exprEqAux binders b b'
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
    if nd != nd' || binders && n != n' then return false
    exprEqAux binders t t' <&&> exprEqAux binders v v' <&&> exprEqAux binders b b'
  -- In order, as `expr_eq_fn.cpp` compares them, not with `KVMap`'s `==`, which ignores it.
  | .mdata m e, .mdata m' e' => exprEqAux binders e e' <&&> return m.entries == m'.entries
  | .proj s i e, .proj s' i' e' =>
    if i != i' || s != s' then return false
    exprEqAux binders e e'
  | _, _ => return false

unsafe def exprEqv (a b : @& Expr) : Bool := (exprEqAux false a b).run' {}
unsafe def exprEqual (a b : @& Expr) : Bool := (exprEqAux true a b).run' {}

/-- The machine's operation `exprEq`: `1` if equal, `0` if not, `2` if it cannot tell. Only on the
machine, which is why `exprEqv` above stays, for Lean's own runtime. -/
@[extern "lean_machine_expr_eqv"] opaque exprEqvPrim (a b : @& Expr) : UInt8
@[extern "lean_machine_expr_equal"] opaque exprEqualPrim (a b : @& Expr) : UInt8

/-- `exprEqv` and `exprEqual`, by the machine's operation, and by them where it cannot tell. -/
unsafe def exprEqvFast (a b : @& Expr) : Bool :=
  match exprEqvPrim a b with | 0 => false | 1 => true | _ => exprEqv a b
unsafe def exprEqualFast (a b : @& Expr) : Bool :=
  match exprEqualPrim a b with | 0 => false | 1 => true | _ => exprEqual a b

def levelKind : Level → Nat
  | .zero => 0 | .succ _ => 1 | .max .. => 2 | .imax .. => 3 | .param _ => 4 | .mvar _ => 5

/-- The order of names in Lean's runtime: component by component from the root, numbers before
strings, a name before those it is a prefix of. `Name.lt` compares prefixes first, which differs
for names of other lengths: `Nat` is before `Mathlib.ArgReorder` for it, and after for the
runtime. -/
def nameLt (a b : Name) : Bool :=
  go a.components b.components
where
  go : List Name → List Name → Bool
    | [], [] => false
    | [], _ => true
    | _, [] => false
    | x :: xs, y :: ys => match x, y with
      | .str _ s, .str _ t => if s < t then true else if t < s then false else go xs ys
      | .num _ i, .num _ j => if i < j then true else if j < i then false else go xs ys
      | .num .., _ => true
      | _, _ => false

unsafe def levelLt (useHash : Bool) (a b : Level) : Bool :=
  if ptrEq a b then false
  else if a.depth != b.depth then a.depth < b.depth
  else if levelKind a != levelKind b then levelKind a < levelKind b
  else if useHash && a.hash != b.hash then a.hash < b.hash
  else if levelEq a b then false
  else match a, b with
    | .param a, .param b => nameLt a b
    | .mvar a, .mvar b => nameLt a.name b.name
    | .succ a, .succ b => levelLt useHash a b
    | .max a b, .max c d | .imax a b, .imax c d =>
      if levelEq a c then levelLt useHash b d else levelLt useHash a c
    | _, _ => false

unsafe def levelsLt (useHash : Bool) : List Level → List Level → Bool
  | [], bs => !bs.isEmpty
  | _, [] => false
  | a :: as, b :: bs => if levelEq a b then levelsLt useHash as bs else levelLt useHash a b

def exprKind : Expr → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5
  | .lam .. => 6 | .forallE .. => 7 | .letE .. => 8 | .lit _ => 9 | .mdata .. => 10 | .proj .. => 11

/-! ### Comparing with a budget

`budgeted_expr_eq_fn` of `kernel/expr_eq_fn.cpp`, rewritten. The comparison gives up when it has
spent its budget, and Lean then takes the answer as unknown: its cache of inferred types evicts the
entry and infers the type again, which takes fresh names. So when the budget runs out changes what
Lean does next, and the accounting is Lean's, step by step and in the same order.

Lean remembers pairs of terms only when both are shared, and a pair met twice is one whose terms are
shared, so this remembers every pair. A string has no address of its own in the machine, so two
strings are never the same object here, and comparing equal ones always costs their bytes. -/

structure Budget where
  left : Nat
  exhausted : Bool := false
  seen : PairSet := {}

abbrev BudgetM := StateM Budget

def spend (n : Nat := 1) : BudgetM Bool := modifyGet fun s =>
  if n > s.left then (false, { s with exhausted := true }) else (true, { s with left := s.left - n })

unsafe def stringEqBudgeted (a b : String) : BudgetM Bool := do
  if ptrEq a b then return true
  let n := a.utf8ByteSize
  if n != b.utf8ByteSize then return false
  spend n <&&> return a == b

/-- What a value of syntax costs: one for each field and element, and the bytes of strings and of
large numbers. Anything else, such as a closure, spends the whole budget. -/
unsafe def charge (o : Obj) : BudgetM Bool := do
  match Files.shape o with
  | .box _ => return true
  | .ctor _ fields _ =>
    unless ← spend fields.size do return false
    fields.allM charge
  | .array xs =>
    unless ← spend xs.size do return false
    xs.allM charge
  | .str s => spend s.utf8ByteSize
  | .nat n | .neg n => spend (8 * ((n.log2 + 64) / 64))
  | .bytes _ | .other _ =>
    modify fun s => { s with exhausted := true }
    return false

unsafe def dataValueEqBudgeted (a b : DataValue) : BudgetM Bool := do
  if ptrEq a b then return true
  match a, b with
  | .ofString s, .ofString t => stringEqBudgeted s t
  | .ofSyntax _, .ofSyntax _ => charge (unsafeCast a) <&&> charge (unsafeCast b) <&&> return a == b
  | _, _ => return a == b

unsafe def mdataEqBudgeted : List (Name × DataValue) → List (Name × DataValue) → BudgetM Bool
  | l@(a :: as), m@(b :: bs) => do
    if ptrEq l m then return true
    unless ← spend do return false
    if a.1 != b.1 then return false
    unless ← dataValueEqBudgeted a.2 b.2 do return false
    mdataEqBudgeted as bs
  | [], [] => return true
  | _, _ => return false

unsafe def exprEqBudgetedAux (binders : Bool) (a b : Expr) (root : Bool := false) : BudgetM Bool := do
  if ptrEq a b then return true
  if a.hash != b.hash then return false
  if exprKind a != exprKind b then return false
  match a, b with
  | .bvar i, .bvar j => return i == j
  | .lit (.natVal n), .lit (.natVal m) => return n == m
  | .lit (.strVal s), .lit (.strVal t) => stringEqBudgeted s t
  | .lit _, .lit _ => return false
  | .mvar i, .mvar j => return i.name == j.name
  | .fvar i, .fvar j => return i.name == j.name
  | .sort u, .sort v => return levelEq u v
  | _, _ =>
  if !root then
    let k := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if (← get).seen.contains k then return true
    modify fun s => { s with seen := s.seen.insert k }
  unless ← spend do return false
  let go := exprEqBudgetedAux binders
  match a, b with
  | .mdata m e, .mdata m' e' => go e e' <&&> mdataEqBudgeted m.entries m'.entries
  | .proj s i e, .proj s' i' e' => go e e' <&&> return s == s' && i == i'
  | .const n us, .const m vs => return n == m && levelsEq us vs
  | .app f x, .app g y => do
    unless ← go x y do return false
    let mut f := f
    let mut g := g
    while f.isApp do
      unless g.isApp do return false
      unless ← spend do return false
      unless ← go f.appArg! g.appArg! do return false
      f := f.appFn!
      g := g.appFn!
    go f g
  | .lam n d e i, .lam n' d' e' i' | .forallE n d e i, .forallE n' d' e' i' =>
    go d d' <&&> go e e' <&&> return !binders || n == n' && i == i'
  | .letE n t v e nd, .letE n' t' v' e' nd' =>
    go t t' <&&> go v v' <&&> go e e' <&&> return nd == nd' && (!binders || n == n')
  | _, _ => return false

unsafe def exprEqBudgeted (binders : Bool) (a b : Expr) (budget : USize) : LBool :=
  let (r, s) := (exprEqBudgetedAux binders a b (root := true)).run { left := budget.toNat }
  if r then .true else if s.exhausted then .undef else .false

unsafe def exprEqualBudgeted (a b : @& Expr) (budget : USize) : BaseIO LBool :=
  return exprEqBudgeted true a b budget
unsafe def exprEqvBudgeted (a b : @& Expr) (budget : USize) : BaseIO LBool :=
  return exprEqBudgeted false a b budget

unsafe def exprLtAux (h : Bool) (a b : Expr) : Bool :=
  if ptrEq a b then false
  else if exprKind a != exprKind b then exprKind a < exprKind b
  else if h && a.hash != b.hash then a.hash < b.hash
  else if exprEqv a b then false
  else match a, b with
    | .lit a, .lit b => Literal.lt a b
    | .bvar a, .bvar b => a < b
    | .mdata _ a, .mdata _ b => exprLtAux h a b
    | .proj s i a, .proj t j b =>
      if !exprEqv a b then exprLtAux h a b
      else if s != t then nameLt s t else i < j
    | .const n us, .const m vs => if n != m then nameLt n m else levelsLt h us vs
    | .app f a, .app g b => if exprEqv f g then exprLtAux h a b else exprLtAux h f g
    | .lam _ d b _, .lam _ d' b' _ | .forallE _ d b _, .forallE _ d' b' _ =>
      if exprEqv d d' then exprLtAux h b b' else exprLtAux h d d'
    | .letE _ t v b n, .letE _ t' v' b' n' =>
      if n != n' then !n
      else if !exprEqv t t' then exprLtAux h t t'
      else if !exprEqv v v' then exprLtAux h v v'
      else exprLtAux h b b'
    | .sort u, .sort v => levelLt h u v
    | .fvar a, .fvar b => nameLt a.name b.name
    | .mvar a, .mvar b => nameLt a.name b.name
    | _, _ => false

unsafe def exprLt (a b : @& Expr) : Bool := exprLtAux false a b
unsafe def exprQuickLt (a b : @& Expr) : Bool := exprLtAux true a b

/-! ## Replacing inside expressions -/

abbrev Cache := Std.HashMap (USize × Nat) Expr

/-- Replace subterms. `skip` says that nothing in a term changes; `leaf` gives a
replacement. Both are given the number of binders crossed. -/
@[specialize] unsafe def replaceAux (skip : Expr → Nat → Bool) (leaf : Expr → Nat → Option Expr)
    (e : @& Expr) (o : Nat) : StateM Cache Expr := do
  if skip e o then return e
  -- As `replace_rec_fn` does: a term met again gives the same result, the same object, so what
  -- Lean's code later compares by address is the same as with Lean's runtime.
  if let some r := (← get)[(ptrAddrUnsafe e, o)]? then return r
  let r ← if let some r := leaf e o then pure r else match e with
    | .app f a => pure <| e.updateApp! (← replaceAux skip leaf f o) (← replaceAux skip leaf a o)
    | .lam _ d b _ =>
      pure <| e.updateLambdaE! (← replaceAux skip leaf d o) (← replaceAux skip leaf b (o + 1))
    | .forallE _ d b _ =>
      pure <| e.updateForallE! (← replaceAux skip leaf d o) (← replaceAux skip leaf b (o + 1))
    | .letE _ t v b _ =>
      pure <| e.updateLetE! (← replaceAux skip leaf t o) (← replaceAux skip leaf v o)
        (← replaceAux skip leaf b (o + 1))
    | .mdata _ b => pure <| e.updateMData! (← replaceAux skip leaf b o)
    | .proj _ _ b => pure <| e.updateProj! (← replaceAux skip leaf b o)
    | _ => pure e
  modify (·.insert (ptrAddrUnsafe e, o) r)
  return r

unsafe def liftBVars (e : @& Expr) (s d : @& Nat) : Expr :=
  if d = 0 || s ≥ e.looseBVarRange then e
  else (replaceAux (fun e o => s + o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i => if i ≥ s + o then some (.bvar (i + d)) else none
      | _ => none) e 0).run' {}

unsafe def lowerBVars (e : @& Expr) (s d : @& Nat) : Expr :=
  if d = 0 || s < d || s ≥ e.looseBVarRange then e
  else (replaceAux (fun e o => s + o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i => if i ≥ s + o then some (.bvar (i - d)) else none
      | _ => none) e 0).run' {}

unsafe def hasLooseBVar (e : @& Expr) (i : @& Nat) : Bool :=
  if i ≥ e.looseBVarRange then false
  else match e with
    | .bvar j => i == j
    | .app f a => hasLooseBVar a i || hasLooseBVar f i
    | .lam _ d b _ | .forallE _ d b _ => hasLooseBVar d i || hasLooseBVar b (i + 1)
    | .letE _ t v b _ => hasLooseBVar t i || hasLooseBVar v i || hasLooseBVar b (i + 1)
    | .mdata _ b | .proj _ _ b => hasLooseBVar b i
    | _ => false

/-- Replace loose variable `i` by `subst i` for `i < n`, and lower the others by `n`. -/
@[specialize] unsafe def instantiateCore (e : @& Expr) (n : Nat) (subst : Nat → Expr) : Expr :=
  if n = 0 || e.looseBVarRange = 0 then e
  else (replaceAux (fun e o => o ≥ e.looseBVarRange)
    (fun e o => match e with
      | .bvar i =>
        if i < o then none
        else if i < o + n then some (liftBVars (subst (i - o)) 0 o)
        else some (.bvar (i - n))
      | _ => none) e 0).run' {}

/-- The machine's operation `instantiate`: `instantiateCore` with `vs`, from the last if `rev`, or
`none` where it leaves it to `instantiateCore`. Only on the machine. -/
@[extern "lean_machine_instantiate"] opaque instantiatePrim (e : Expr) (vs : Array Expr) (rev : Bool) :
  Option Expr

unsafe def instantiate1 (e v : @& Expr) : Expr := instantiateCore e 1 fun _ => v
unsafe def instantiate (e : @& Expr) (vs : @& Array Expr) : Expr :=
  instantiateCore e vs.size fun i => vs[i]!
unsafe def instantiateRev (e : @& Expr) (vs : @& Array Expr) : Expr :=
  instantiateCore e vs.size fun i => vs[vs.size - 1 - i]!
unsafe def instantiateRange (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRange"
  else instantiateCore e (n - b) fun i => vs[b + i]!
unsafe def instantiateRevRange (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRevRange"
  else instantiateCore e (n - b) fun i => vs[n - 1 - i]!

/-! The same by the machine's operation, and by `instantiateCore` where it leaves them to it. These
are the machine's; the ones above stay for Lean's own runtime, which has no such operation. -/

@[inline] unsafe def instantiateBy (e : @& Expr) (vs : Array Expr) (rev : Bool) : Expr :=
  if vs.size = 0 || e.looseBVarRange = 0 then e
  else match instantiatePrim e vs rev with
    | some r => r
    | none => instantiateCore e vs.size fun i => if rev then vs[vs.size - 1 - i]! else vs[i]!

unsafe def instantiate1Fast (e v : @& Expr) : Expr := instantiateBy e #[v] false
unsafe def instantiateFast (e : @& Expr) (vs : @& Array Expr) : Expr := instantiateBy e vs false
unsafe def instantiateRevFast (e : @& Expr) (vs : @& Array Expr) : Expr := instantiateBy e vs true
unsafe def instantiateRangeFast (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRange"
  else if b == 0 && n == vs.size then instantiateBy e vs false
  else instantiateBy e (vs.extract b n) false
unsafe def instantiateRevRangeFast (e : @& Expr) (b n : @& Nat) (vs : @& Array Expr) : Expr :=
  if b > n || n > vs.size then panic! "invalid range for Expr.instantiateRevRange"
  else if b == 0 && n == vs.size then instantiateBy e vs true
  else instantiateBy e (vs.extract b n) true

unsafe def abstractRange (e : @& Expr) (n : @& Nat) (xs : @& Array Expr) : Expr :=
  if !e.hasFVar && !e.hasMVar then e
  else
    let n := min n xs.size
    let rec find (same : Expr → Bool) (o i : Nat) : Option Expr :=
      match i with
      | 0 => none
      | i + 1 => if same xs[i]! then some (.bvar (o + n - i - 1)) else find same o i
    (replaceAux (fun e _ => !e.hasFVar && !e.hasMVar)
      (fun e o => match e with
        | .fvar x => find (fun | .fvar y => x.name == y.name | _ => false) o n
        | .mvar x => find (fun | .mvar y => x.name == y.name | _ => false) o n
        | _ => none) e 0).run' {}

unsafe def abstract (e : @& Expr) (xs : @& Array Expr) : Expr := abstractRange e xs.size xs

@[specialize] unsafe def replaceCore (f : Expr → Option Expr) (e : @& Expr) :
    StateM (Std.HashMap USize Expr) Expr := do
  if let some r := (← get)[addrKey e]? then return r
  let r ← match f e with
    | some r => pure r
    | none => match e with
      | .app g a => pure <| e.updateApp! (← replaceCore f g) (← replaceCore f a)
      | .lam _ d b _ => pure <| e.updateLambdaE! (← replaceCore f d) (← replaceCore f b)
      | .forallE _ d b _ => pure <| e.updateForallE! (← replaceCore f d) (← replaceCore f b)
      | .letE _ t v b _ =>
        pure <| e.updateLetE! (← replaceCore f t) (← replaceCore f v) (← replaceCore f b)
      | .mdata _ b => pure <| e.updateMData! (← replaceCore f b)
      | .proj _ _ b => pure <| e.updateProj! (← replaceCore f b)
      | _ => pure e
  modify (·.insert (addrKey e) r)
  return r

unsafe def replaceExpr (f : @& (Expr → Option Expr)) (e : @& Expr) : Expr :=
  (replaceCore f e).run' {}

/-- What `instantiateLevelParams` replaces a constant or a sort by. -/
@[inline] def levelLeaf (ps : List Name) (us : List Level) (e : Expr) : Option Expr :=
  match e with
  | .const _ vs => some (e.updateConst! (vs.map (·.instantiateParams ps us)))
  | .sort u => some (e.updateSort! (u.instantiateParams ps us))
  | _ => none

unsafe def instantiateLevelParams (e : @& Expr) (ps : @& List Name) (us : @& List Level) : Expr :=
  if !e.hasLevelParam then e
  else (replaceAux (fun e _ => !e.hasLevelParam) (fun e _ => levelLeaf ps us e) e 0).run' {}

/-- The machine's operations `leaves` and `replaceLeaves`: the constants and sorts with level
parameters, once for each number of binders around them, as `instantiateLevelParams` meets them;
and the term with them replaced, in that order, shared as `instantiateLevelParams` shares. Only on
the machine. -/
@[extern "lean_machine_leaves"] opaque leavesPrim (e : Expr) : Option (Array Expr)
@[extern "lean_machine_replace_leaves"] opaque replaceLeavesPrim (e : Expr) (rs : Array Expr) : Option Expr

/-- `instantiateLevelParams` by the machine's operations: Lean replaces the constants and sorts,
the machine the rest. -/
unsafe def instantiateLevelParamsFast (e : @& Expr) (ps : @& List Name) (us : @& List Level) : Expr :=
  if !e.hasLevelParam then e
  else match leavesPrim e with
    | none => instantiateLevelParams e ps us
    | some ls =>
      match replaceLeavesPrim e (ls.map fun l => (levelLeaf ps us l).getD l) with
      | some r => r
      | none => instantiateLevelParams e ps us

/-- Search before subterms. `p` answers 0 for found, 1 to search the subterms, 2 to skip them. -/
@[specialize] unsafe def findCore (partialApps : Bool) (p : Expr → UInt8) (e : @& Expr) (skipTest : Bool) :
    StateM (Std.HashSet USize) (Option Expr) := do
  let deep := !skipTest && e.approxDepth ≥ shallow
  if deep then
    if (← get).contains (addrKey e) then return none
    modify (·.insert (addrKey e))
  let r := if skipTest then 1 else p e
  if r == 0 then return some e
  if r == 2 then return none
  match e with
  | .app f a =>
    if let some r ← findCore partialApps p f (!partialApps && f.isApp) then return some r
    findCore partialApps p a false
  | .lam _ d b _ | .forallE _ d b _ =>
    if let some r ← findCore partialApps p d false then return some r
    findCore partialApps p b false
  | .letE _ t v b _ =>
    if let some r ← findCore partialApps p t false then return some r
    if let some r ← findCore partialApps p v false then return some r
    findCore partialApps p b false
  | .mdata _ b | .proj _ _ b => findCore partialApps p b false
  | _ => return none

unsafe def findExpr (p : @& (Expr → Bool)) (e : @& Expr) : Option Expr :=
  (findCore true (fun e => if p e then 0 else 1) e false).run' {}
unsafe def findExtExpr (p : @& (Expr → Expr.FindStep)) (e : @& Expr) : Option Expr :=
  (findCore false (fun e => match p e with | .found => 0 | .visit => 1 | .done => 2) e false).run' {}

def exprToString (e : @& Expr) : String := toString (repr e)

def byteSliceBeq (a b : @& ByteSlice) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]? != b[i]? then return false
  return true

/-! ## The kernel -/

@[extern "lean_elab_environment_update_base_after_kernel_add"]
opaque updateBase (env : Environment) (kenv : Kernel.Environment) : Environment

open Lean4Lean Lean4Lean.TypeChecker in
/-- The part of `Lean4Lean.addTheorem` that checks a theorem's statement. -/
def checkStatement (env : Kernel.Environment) (v : TheoremVal) : Except Kernel.Exception Unit :=
  M.run env (safety := .safe) (lctx := {}) (lparams := v.levelParams) (fuel := {}) do
    checkConstantVal env v.toConstantVal
    if !(← isProp v.type) then
      throw <| .thmTypeIsNotProp env v.name v.type

/-- Add a declaration, and check a theorem's proof in a task of its own: see `LeanMachine.Proofs`. -/
unsafe def addLaterImpl (env : Kernel.Environment) (d : @& Declaration) :
    Except Kernel.Exception Kernel.Environment :=
  unsafeBaseIO do
    match d with
    | .thmDecl v =>
      if !(← Proofs.deferRef.get) then return Lean4Lean.addDecl env d
      if let .error e := checkStatement env v then return .error e
      let t := Task.spawn fun _ => (Lean4Lean.addTheorem env v).map fun _ => ()
      Proofs.pending.modify (·.push t)
      return .ok (env.addConst (.thmInfo v))
    | d => return Lean4Lean.addDecl env d

@[implemented_by addLaterImpl]
opaque addLater (env : Kernel.Environment) (d : @& Declaration) :
    Except Kernel.Exception Kernel.Environment

/-- Lean limits the time and the depth of the recursion. The checker has limits of its own. -/
def kernelAddDecl (env : Kernel.Environment) (_ _ : USize) (d : @& Declaration)
    (_ : @& Option IO.CancelToken) : Except Kernel.Exception Kernel.Environment :=
  addLater env d
def kernelAddUnchecked (env : Kernel.Environment) (d : @& Declaration) :
    Except Kernel.Exception Kernel.Environment :=
  Lean4Lean.addDecl env d (check := false)
def elabAddDecl (env : Environment) (_ _ : USize) (d : @& Declaration)
    (_ : @& Option IO.CancelToken) : Except Kernel.Exception Environment :=
  updateBase env <$> addLater env.toKernelEnv d
def elabAddUnchecked (env : Environment) (d : @& Declaration) : Except Kernel.Exception Environment :=
  updateBase env <$> Lean4Lean.addDecl env.toKernelEnv d (check := false)

def casesOn (env : Kernel.Environment) (n : @& Name) : Except Kernel.Exception Declaration :=
  Kernel.mkCasesOn env.find? n

/-- Run the type checker on terms that may use any universe parameters. -/
def checkIn (env : Environment) (lctx : LocalContext) (es : List Expr) (x : Lean4Lean.TypeChecker.M α) :
    Except Kernel.Exception α :=
  let params := (es.foldl collectLevelParams {}).params.toList
  x.run env.toKernelEnv (lctx := lctx) (lparams := params)

def kernelCheck (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  checkIn env lctx [e] (Lean4Lean.TypeChecker.checkType e)
def kernelWhnf (env : Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  checkIn env lctx [e] (Lean4Lean.TypeChecker.whnf e)
def kernelIsDefEq (env : Environment) (lctx : LocalContext) (a b : Expr) : Except Kernel.Exception Bool :=
  checkIn env lctx [a, b] (Lean4Lean.TypeChecker.isDefEq a b)

end LeanMachine.Support
