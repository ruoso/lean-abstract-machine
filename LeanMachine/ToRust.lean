import LeanMachine.FromIR

/-!
# Translation to Rust

Writes a core program as a Rust program, which uses the runtime in `rust/src/rt.rs`. The Rust
compiler makes machine code of it, so nothing interprets it any more.

* Every function of the program becomes a Rust function, without `unsafe`. The operations are
  those of the interpreter in Rust, with the same checks.
* The types in Lean's IR say which values are fixed-width numbers. Those are Rust numbers here,
  and only become values of the machine where they have to.
* A parameter that the IR marks as borrowed is a reference, so that passing it costs nothing.
* A join point is the code after a labelled block, and a jump leaves that block.
* A function that ends by calling itself is a loop. Other calls at the end of a function forget
  all values first, as the machine does, but may still use stack.

A value of the wrong type is a trap, as in the machine, but may be noticed earlier: where it is
passed to a function, and not only where it is used.
-/

namespace LeanMachine.ToRust

open Lean (Name)
open LeanMachine.Core

/-- How Rust holds a value: as a number of this type, or if there is none, as a `Val`. -/
abbrev Rep := Option IntTy

structure Sig where
  /-- The parameters, and whether each is borrowed. -/
  params : Array (Rep × Bool)
  ret : Rep := none
  deriving Inhabited

def Sig.ofDecl (d : Lean.IR.Decl) : Sig where
  params := d.params.map fun p =>
    let rep := FromIR.intTy? p.ty
    (rep, p.borrow && rep.isNone)
  ret := if d.params.isEmpty then none else FromIR.intTy? d.resultType

def Rep.rust (r : Rep) : String := if r.isSome then "u64" else "Val"

def tyName : IntTy → String
  | .u8 => "Ty::U8" | .u16 => "Ty::U16" | .u32 => "Ty::U32" | .u64 => "Ty::U64" | .usize => "Ty::Usize"

/-! ## Operations -/

/-- The Rust expression for a constant of one of the enumerations in `prim.rs`, which have the
same names except for a few. -/
def constant {α : Type} [Repr α] (a : α) : String :=
  let word (w : String) : String :=
    match w.splitOn "." with
    | ["LeanMachine", "Core", type, name] =>
      let upper := match name with
        | "land" => "And" | "lor" => "Or" | "strGet?" => "StrGetOpt"
        | "tdiv" => "TDiv" | "tmod" => "TMod" | "ediv" => "EDiv" | "emod" => "EMod"
        | _ =>
          if type == "FloatOp" && name == "div" then "TDiv"
          else if name.startsWith "uint" then "UInt" ++ name.drop 4
          else if name.startsWith "sint" then "SInt" ++ name.drop 4
          else name.capitalize
      let type := match type with
        | "BinOp" => "Bin" | "FloatOp" => "IntOp" | "IntTy" => "Ty" | t => t
      s!"{type}::{upper}"
    | _ => match w with
      | "some" => "Some" | "none" => "None" | w => w
  -- `A.f (B.g) x` becomes `A::f(B::g, x)`.
  let text := ((repr a).pretty 1000000).replace "(" " ( " |>.replace ")" " ) "
  let words := (text.splitOn " ").filter (· ≠ "")
  -- Every application is in parentheses, except the outermost one.
  let rec go (fuel : Nat) (ws : List String) (parts : List String) : String × List String :=
    let close (parts : List String) : String :=
      match parts.reverse with
      | [] => ""
      | [f] => f
      | f :: xs => s!"{f}({", ".intercalate xs})"
    match fuel, ws with
    | 0, _ | _, [] => (close parts, [])
    | _, ")" :: ws => (close parts, ws)
    | fuel + 1, "(" :: ws => let (s, ws) := go fuel ws []; go fuel ws (s :: parts)
    | fuel + 1, w :: ws => go fuel ws (word w :: parts)
  (go (words.length + 1) words []).1

/-- Which operations take their arguments, to update one in place. As in `prim.rs`. -/
def consumes : Prim → Bool
  | .last _ | .objSetField | .objSetTag | .objSetScalar | .strAppend | .strPush | .strSet
  | .arrPush | .arrPop | .arrSetD | .arrSwapD | .arrSet _ | .arrSwap | .bytesPush | .bytesSetD
  | .bytesCopySlice | .arrReplicate => true
  | _ => false

/-- The type of the result, if it always is a fixed-width number. -/
def primRep : Prim → Rep
  | .uintBin t _ | .uintNot t | .uintNeg t | .uintLog2 t | .uintOfNat t | .uintCast _ t
  | .sintBin t _ | .sintOfInt t => some t
  | .natCmp _ | .intCmp _ | .uintCmp .. | .sintCmp .. | .floatCmp _ | .floatIsNaN | .floatIsInf
  | .boolAnd | .boolOr | .nameEq | .strEq | .strLt | .strCompare | .strAtEnd | .strIsValidPos
  | .strGetByte _ | .strMemEq | .bytesGet _ | .bytesGetD | .bytesValid => some .u8
  | .strGet | .strGetFast | .mixHash32 | .float32ToBits => some .u32
  | .mixHash | .firstScalar | .strHash | .floatToBits | .floatToU64 => some .u64
  | .arrUSize => some .usize
  | _ => none

/-- The operands that have to be fixed-width numbers. The others are values of any kind. -/
def primParams (p : Prim) (n : Nat) : Array Rep :=
  match p with
  | .uintBin t _ | .uintCmp t _ | .sintBin t _ | .sintCmp t _ => #[some t, some t]
  | .uintNot t | .uintNeg t | .uintLog2 t | .uintToNat t | .uintCast t _ | .sintToInt t => #[some t]
  | .boolAnd | .boolOr => #[some .u8, some .u8]
  | .mixHash => #[some .u64, some .u64]
  | .mixHash32 => #[some .u32, some .u32]
  | .strPush => #[none, some .u32]
  | .bytesPush => #[none, some .u8]
  | .strGetByte t | .arrGet t | .bytesGet t => #[none, t]
  | .arrSet t => #[none, t, none]
  | _ => .replicate n none

/-- A Rust function for one operation. The compiler sees which one it is, and so makes no more
code than that operation needs. -/
def primFn (id : Nat) (p : Prim) (n : Nat) : String :=
  let own := consumes p
  let reps := (primParams p n).extract 0 n
  let params := reps.mapIdx fun i r => s!"x{i}: {if own || r.isSome then r.rust else "&Val"}"
  let args := reps.mapIdx fun i r =>
    match r with
    | some t => if own then s!"Val::num({tyName t}, x{i})" else s!"&num({tyName t}, x{i})"
    | none => s!"x{i}"
  let args := ", ".intercalate args.toList
  let call :=
    if own then s!"consume({constant p}, [{args}])"
    else if n = 0 || n > 3 then s!"look({constant p}, &[{args}])"
    else s!"look{n}({constant p}, {args})"
  let (ret, call) := match primRep p with
    | some t => ("u64", s!"uint({tyName t}, {call})")
    | none => ("Val", call)
  s!"#[inline]\nfn p{id}({", ".intercalate params.toList}) -> Res<{ret}> \{\n{call}\n}\n"

def sysRep : Sys → Rep
  | .addr => some .usize
  | .initializing | .threadState => some .u8
  | _ => none

/-- The operations with a function of their own, which only borrows the first operand. -/
def sysFn : Sys → Option String
  | .addr => some "addr" | .getRef => some "get_ref" | .takeRef => some "take_ref"
  | .setRef => some "set_ref" | .swapRef => some "swap_ref"
  | _ => none

/-! ## Literals -/

/-- A string literal. Everything but plain ASCII is written by number. -/
def quote (s : String) : String :=
  let char (c : Char) : String :=
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if ' ' ≤ c && c ≤ '~' then c.toString
    else "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
  "\"" ++ s.foldl (fun r c => r ++ char c) "" ++ "\""

partial def digits (n : Nat) : List Nat := if n = 0 then [] else n % 2 ^ 64 :: digits (n / 2 ^ 64)

/-- A literal that takes no memory, or the code that makes one that does. -/
def literal : Val → Except String (String ⊕ String)
  | .nat n => return if n < 2 ^ 64 then .inl s!"Val::Nat({n})" else .inr s!"Lit::Nat(&{digits n})"
  | .uint t n => return .inl s!"Val::num({tyName t}, {n})"
  | .ctor tag #[] ⟨#[]⟩ 0 => return .inl s!"Val::Enum({tag})"
  | .erased => return .inl "Val::ERASED"
  | .str s => return .inr s!"Lit::Str({quote s})"
  | v => throw s!"unexpected literal {repr v}"

/-! ## Functions -/

abbrev Vars := Nat
def Vars.has (s : Vars) (x : Nat) : Bool := s.testBit x
def Vars.add (s : Vars) (x : Nat) : Vars := s ||| (1 <<< x)

def exprUses : Core.Expr → Array Var
  | .ctor _ xs _ | .prim _ xs | .fap _ xs | .pap _ xs | .sys _ xs => xs
  | .proj _ x | .getScalar _ _ _ x | .getFloat _ _ x | .unbox _ x | .setConst _ x | .force x
  | .wait x | .spawn x | .await x | .memo x => #[x]
  | .arrGetD d xs i => #[d, xs, i]
  | .ap x ys => ys.push x
  | .resolve p x => #[p, x]
  | .lit _ | .const _ | .thread | .newPromise => #[]

/-- The variables below `depth`. -/
def Vars.below (s : Vars) (depth : Nat) : Vars := s % (1 <<< depth)

/-- The bindings that a body uses, or the code that it jumps to. It has `depth` bindings, and
`joins` says what the join points in scope use. -/
partial def usedBy (depth : Nat) (joins : List Vars) (b : Body) (acc : Vars := 0) : Vars :=
  let all (xs : Array Var) (acc : Vars) : Vars := xs.foldl (fun s x => s.add x.i) acc
  match b with
  | .ret x => acc.add x.i
  | .bind e b => usedBy (depth + 1) joins b (all (exprUses e) acc)
  | .drop x b | .setTag x _ b => usedBy depth joins b (acc.add x)
  | .setField x _ y b | .setScalar x _ _ _ y b => usedBy depth joins b ((acc.add x).add y.i)
  | .join n j b =>
    let used := (usedBy (depth + n) joins j).below depth
    usedBy depth (used :: joins) b (acc ||| used)
  | .jmp j ys => all ys (acc ||| joins.getD j 0)
  | .case x alts d =>
    let acc := alts.foldl (fun s a => usedBy depth joins a.2 s) (acc.add x)
    match d with | some b => usedBy depth joins b acc | none => acc
  | .unreachable | .missing _ => acc

/-- What is known of a binding. -/
structure Local where
  rep : Rep := none
  /-- It is a reference to a value that something else holds: the caller, or `root`. -/
  borrowed : Bool := false
  /-- The binding that has to stay for as long as this reference is used. -/
  root : Option Nat := none
  /-- It still has its value. -/
  live : Bool := true
  /-- It is gone, and the fields that the code reads from it are in variables of their own. -/
  opened : Bool := false
  deriving Inhabited

def Local.owned (l : Local) : Bool := l.live && l.rep.isNone && !l.borrowed

/-- Whether binding `y` can be a reference into what `x` holds, in the code that follows: nothing
uses `y` after `x` is moved, dropped or changed, and nothing changes `y` itself. If `x` is `none`,
the caller holds it. `gone` says whether `x` is gone already. Rust checks the same again. -/
partial def borrows (x : Option Nat) (y : Nat) (b : Body) (depth : Nat) (gone : Bool := false) : Bool :=
  let uses (xs : Array Var) : Bool := xs.any (·.i == y)
  let moves (xs : Array Var) : Bool := xs.any fun v => some v.i == x && v.move
  let ok (xs : Array Var) : Bool := !(uses xs && (gone || moves xs))
  match b with
  | .ret v => ok #[v]
  | .bind e b => let xs := exprUses e; ok xs && borrows x y b (depth + 1) (gone || moves xs)
  | .drop z b => borrows x y b depth (gone || some z == x)
  | .setField z _ v b | .setScalar z _ _ _ v b =>
    z != y && ok #[v] && borrows x y b depth (gone || some z == x || moves #[v])
  | .setTag z _ b => z != y && borrows x y b depth (gone || some z == x)
  | .join n j b =>
    -- A jump forgets what the code there doesn't use.
    let used := usedBy (depth + n) [] j
    let stays := match x with | some x => used.has x | none => true
    (!used.has y || stays) && borrows x y j (depth + n) (!stays) && borrows x y b depth gone
  | .jmp _ ys => ok ys
  | .case z alts d =>
    !(z == y && gone) && alts.all (fun a => borrows x y a.2 depth gone) &&
      (match d with | some b => borrows x y b depth gone | none => true)
  | .unreachable | .missing _ => true

/-- The fields that the code reads from `x` before it drops `x`, each with the binding that gets
it, and whether that could be a reference instead. `none` if it isn't certain that nothing else
happens to `x`. -/
partial def opens (x : Nat) (b : Body) (depth : Nat) (acc : Array (Nat × Nat × Bool) := #[]) :
    Option (Array (Nat × Nat × Bool)) :=
  match b with
  | .bind e b =>
    match e with
    | .proj i v =>
      if v.i != x then opens x b (depth + 1) acc
      else
        let acc := acc.push (depth, i, !v.move && borrows (some x) depth b (depth + 1))
        if v.move then some acc else opens x b (depth + 1) acc
    | _ => if (exprUses e).any (·.i == x) then none else opens x b (depth + 1) acc
  | .drop z b => if z == x then some acc else opens x b depth acc
  | .setField z _ v b | .setScalar z _ _ _ v b => if z == x || v.i == x then none else opens x b depth acc
  | .setTag z _ b => if z == x then none else opens x b depth acc
  | .join _ _ b => opens x b depth acc
  | _ => none

/-- Leaves out branches that are never taken, because the number to branch on is a literal. The
code from Lean has many, as `isShared` always says yes. `lits` has the bindings that are known to
be a number, and the state what the jumps to each join point give. -/
partial def prune (lits : Array (Option Nat)) (joins : List Nat) (b : Body) :
    StateM (Array (Array (Option (Option Nat)))) Body := do
  match b with
  | .bind e b => return .bind e (← prune (lits.push (if let .lit (.uint _ n) := e then some n.toNat else none)) joins b)
  | .drop x b => return .drop x (← prune lits joins b)
  | .setField x i y b => return .setField x i y (← prune lits joins b)
  | .setScalar x w o n y b => return .setScalar x w o n y (← prune lits joins b)
  | .setTag x t b => return .setTag x t (← prune lits joins b)
  | .join n jp b =>
    let i ← modifyGet fun s => (s.size, s.push (.replicate n none))
    let b ← prune lits (i :: joins) b
    return .join n (← prune (lits ++ (← get)[i]!.map (·.getD none)) joins jp) b
  | .jmp j ys =>
    if let some i := joins[j]? then
      modify fun s => s.modify i fun ps => ps.mapIdx fun k p =>
        let new := (ys[k]?.bind (lits[·.i]?)).getD none
        match p with
        | none => some new
        | some old => some (if old == new then old else none)
    return b
  | .case x alts d =>
    let taken := ((lits[x]?).getD none).bind fun n => ((alts.find? (·.1 == n)).map (·.2)).or d
    match taken with
    | some b => prune lits joins b
    | none =>
      let alts ← alts.mapM fun a => return (a.1, ← prune lits joins a.2)
      return .case x alts (← d.mapM (prune lits joins))
  | .ret _ | .unreachable | .missing _ => return b

structure Join where
  depth : Nat
  /-- How its parameters are held. -/
  reps : Array Rep
  /-- What the code there uses. -/
  used : Vars
  label : Nat

structure Ctx where
  self : FnId
  sigs : Array Sig
  /-- Whether there are closures of this function. -/
  closed : Bool := true
  /-- The crate that has each function. Empty if there is only one. -/
  home : Array Nat := #[]
  deriving Inhabited

/-- How this function refers to another one. -/
def Ctx.path (c : Ctx) (f : FnId) : String :=
  let there := c.home[f]?.getD 0
  if there == c.home[c.self]?.getD 0 then s!"f{f}" else s!"c{there}::f{f}"

structure State where
  out : String := ""
  /-- How many literals other crates have, whose numbers come first. -/
  before : Nat := 0
  /-- Code for the literals that need memory. -/
  lits : Array String := #[]
  /-- The operations used, with their number of operands. -/
  prims : Array (Prim × Nat) := #[]
  /-- The last number used in a name. -/
  next : Nat := 0
  /-- Whether the function calls itself at its end. -/
  loops : Bool := false
  /-- How the parameters of the function's join points are held, in order. -/
  joins : List (Array Rep) := []

abbrev Gen := ReaderT Ctx (ExceptT String (StateM State))

def line (s : String) : Gen Unit := modify fun st => { st with out := st.out ++ s ++ "\n" }
def fresh : Gen Nat := modifyGet fun st => (st.next + 1, { st with next := st.next + 1 })

abbrev Env := Array Local

/-- How an operand is needed: as a reference, as a value, or as a number. -/
inductive Mode where
  | ref | own | uint (t : IntTy)
  deriving BEq

def Mode.ofParam : Rep × Bool → Mode
  | (some t, _) => .uint t
  | (none, true) => .ref
  | (none, false) => .own

def boxed (x : Nat) : Rep → String
  | some t => s!"Val::num({tyName t}, v{x})"
  | none => s!"v{x}"

/-- The operands of one expression, and the bindings after it. Those that are to be forgotten,
but can only be after the expression, are returned too. -/
def operands (env : Env) (xs : Array (Var × Mode)) : Gen (Array String × Env × Array Nat) := do
  let mut out := #[]
  let mut env' := env
  let mut drops := #[]
  for (x, mode) in xs, k in [0:xs.size] do
    let some l := env[x.i]? | throw "unbound variable"
    let last := xs.any fun (y, _) => y.i == x.i && y.move
    let later := (xs.extract (k + 1) xs.size).any (·.1.i == x.i)
    let shown := if l.live then boxed x.i l.rep else "Val::ERASED"
    let simple := l.live && l.rep.isNone
    let s ← match mode with
      | .uint t =>
        if l.live && l.rep == some t then pure s!"v{x.i}"
        else do
          let t' ← fresh
          line s!"let t{t'} = m.ok(({shown}).uint({tyName t}));"
          pure s!"t{t'}"
      | .ref => pure (if simple && l.borrowed then shown else s!"&{shown}")
      | .own =>
        if !simple then pure shown
        -- A reference in the same expression still needs the value.
        else if l.owned && last && !xs.any fun (y, m) => y.i == x.i && m == .ref then
          if later then pure s!"{shown}.clone()" else pure shown
        else pure s!"{shown}.clone()"
    out := out.push s
    if last && !later then
      if l.owned && s != s!"v{x.i}" then drops := drops.push x.i
      env' := env'.set! x.i { l with live := false }
  return (out, env', drops)

def dropAll (xs : Array Nat) : Gen Unit := xs.forM fun x => line s!"m.done(v{x});"

def ownedIn (env : Env) (keep : Vars := 0) : Array Nat :=
  (Array.range env.size).filter fun i => env[i]!.owned && !keep.has i

/-- From one representation to another. -/
def convert (e : String) (src dst : Rep) : Gen String := do
  match src, dst with
  | none, none => return e
  | some s, some t =>
    if s == t then return e
    let k ← fresh
    line s!"let t{k} = {e};"
    return s!"m.ok(Val::num({tyName s}, t{k}).uint({tyName t}))"
  | some s, none => return s!"Val::num({tyName s}, {e})"
  | none, some t =>
    let k ← fresh
    line s!"let t{k} = {e};"
    return s!"m.ok(t{k}.uint({tyName t}))"

/-- The result of a call at the end of the function. -/
def giveBack (call : String) (rep : Rep) : Gen Unit := do
  let ctx ← read
  line s!"return {← convert call rep ctx.sigs[ctx.self]!.ret};"

/-- A call at the end of the function. `args` are the arguments, with the bindings after them. -/
def tailCall (env : Env) (xs : Array (Var × Mode)) (rep : Rep) (call : Array String → String) : Gen Unit := do
  let (args, env', _) ← operands env xs
  -- What the arguments refer to has to stay.
  let refs : Vars := xs.foldl (init := 0) fun s (x, m) =>
    if m == .ref then Vars.add s ((env[x.i]?.bind (·.root)).getD x.i) else s
  let mut names := #[]
  for a in args, (_, mode) in xs do
    if mode == .own then
      let k ← fresh
      line s!"let t{k} = {a};"
      names := names.push s!"t{k}"
    else names := names.push a
  let gone (i : Nat) : Bool := args.any (· == s!"v{i}") && env[i]!.owned
  dropAll ((ownedIn env refs).filter (!gone ·))
  let _ := env'
  giveBack (call names) rep

def bindTo (k : Nat) (e : String) : Gen Unit := line s!"let mut v{k} = {e};"

def list (xs : Array String) : String := ", ".intercalate xs.toList
def tuple (xs : Array String) : String := "(" ++ String.join (xs.toList.map (· ++ ", ")) ++ ")"

/-- An expression other than a call at the end of the function. It becomes the next binding. -/
def expr (env : Env) (e : Core.Expr) : Gen Env := do
  let ctx ← read
  let k := env.size
  let simple (xs : Array Var) (mode : Mode) (rep : Rep) (f : Array String → String) : Gen Env := do
    let (args, env, drops) ← operands env (xs.map (·, mode))
    bindTo k (f args)
    dropAll drops
    return env.push { rep }
  match e with
  | .lit (.uint t n) => bindTo k s!"{n}u64"; return env.push { rep := some t }
  | .lit v =>
    match literal v with
    | .ok (.inl s) => bindTo k s
    | .ok (.inr s) =>
      let i := (← get).before + (← get).lits.size
      modify fun st => { st with lits := st.lits.push s }
      bindTo k s!"m.lits[{i}].clone()"
    | .error e => throw e
    return env.push {}
  | .ctor tag xs scalars => simple xs .own none fun a =>
    if a.size ≤ 8 then s!"m.ctor{a.size}({tag}, {scalars}, [{list a}])" else s!"m.ctor_many({tag}, {scalars}, vec![{list a}])"
  | .proj i x => simple #[x] .ref none fun a => s!"m.ok(Val::field({a[0]!}, {i}))"
  | .getScalar t w o x =>
    simple #[x] .ref (some t) fun a => s!"m.ok(Val::scalar({a[0]!}, {w}, {o}, {t.bytes}))"
  | .getFloat w o x =>
    simple #[x] .ref none fun a => s!"Val::Float(m.ok(Val::scalar({a[0]!}, {w}, {o}, 8)))"
  | .prim p xs =>
    let i ← match (← get).prims.findIdx? (· == (p, xs.size)) with
      | some i => pure i
      | none => modifyGet fun st => (st.prims.size, { st with prims := st.prims.push (p, xs.size) })
    let reps := primParams p xs.size
    unless reps.size = xs.size do throw "wrong number of operands"
    let modes := reps.map fun
      | some t => Mode.uint t
      | none => if consumes p then .own else .ref
    let (args, env, drops) ← operands env (xs.zip modes)
    bindTo k s!"m.ok(p{i}({list args}))"
    dropAll drops
    return env.push { rep := primRep p }
  | .arrGetD d xs i =>
    simple #[xs, i, d] .ref none fun a => s!"m.ok(Val::get_or({list a}))"
  | .unbox t x => simple #[x] (.uint t) (some t) (·[0]!)
  | .fap f xs =>
    let some sig := ctx.sigs[f]? | throw "unknown function"
    unless sig.params.size = xs.size do throw "wrong number of arguments"
    let (args, env, drops) ← operands env (xs.zip (sig.params.map .ofParam))
    bindTo k s!"{ctx.path f}({list (#["m"] ++ args)})"
    dropAll drops
    return env.push { rep := sig.ret }
  | .pap f xs =>
    simple xs .own none fun a => s!"Val::Clo(Rc::new(Clo \{ f: {f}, args: vec![{list a}] }))"
  | .ap x ys =>
    let (args, env, drops) ← operands env ((ys.push x).map (·, .own))
    bindTo k s!"m.apply({args.back!}, &mut *ManuallyDrop::new([{list args.pop}]))"
    dropAll drops
    return env.push {}
  | .const f => bindTo k s!"m.constant({f}, {ctx.path f})"; return env.push {}
  | .setConst f x => simple #[x] .own none fun a => s!"m.set_constant({f}, {a[0]!})"
  | .sys op xs =>
    if let some f := sysFn op then
      let (args, env, drops) ← operands env (xs.mapIdx fun i x => (x, if i = 0 then .ref else .own))
      bindTo k s!"m.{f}({list args})"
      dropAll drops
      return env.push { rep := sysRep op }
    simple xs .own none (fun a => s!"m.sys({constant op}, [{list a}])") >>= fun env => do
      let some t := sysRep op | return env
      line s!"let mut v{k} = m.ok(v{k}.uint({tyName t}));"
      return env.set! k { rep := some t }
  | .force x => simple #[x] .own none fun a => s!"m.force({a[0]!})"
  | .thread => bindTo k "m.thread()"; return env.push { rep := some .u64 }
  | .wait x => simple #[x] .own none fun a => s!"m.wait({a[0]!})"
  | .spawn _ | .newPromise | .resolve .. | .await _ | .memo _ => throw "machine tasks in compiled code"

/-- How the result of an expression is held. -/
def exprRep (sigs : Array Sig) : Core.Expr → Rep
  | .lit (.uint t _) | .getScalar t .. | .unbox t _ => some t
  | .prim p _ => primRep p
  | .fap f _ => (sigs[f]?.map (·.ret)).getD none
  | .sys op _ => sysRep op
  | .thread => some .u64
  | _ => none

/-- How to hold the parameters of all join points, in the order in which `body` gets to them: as
numbers, if all jumps there give numbers of one type. `env` and `joins` are for the bindings and
join points in scope, the latter by position in the result. -/
partial def joinReps (sigs : Array Sig) (env : Array Rep) (joins : List Nat) (b : Body) :
    StateM (Array (Array (Option Rep))) Unit := do
  match b with
  | .bind e b => joinReps sigs (env.push (exprRep sigs e)) joins b
  | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => joinReps sigs env joins b
  | .join n jp b =>
    let i ← modifyGet fun s => (s.size, s.push (.replicate n none))
    joinReps sigs env (i :: joins) b
    joinReps sigs (env ++ (← get)[i]!.map (·.getD none)) joins jp
  | .jmp j ys =>
    let some i := joins[j]? | return
    modify fun s => s.modify i fun reps => reps.mapIdx fun k r =>
      let new := (ys[k]?.bind (env[·.i]?)).getD none
      match r with
      | none => some new
      | some old => some (if old == new then old else none)
  | .case _ alts d => do
    let mut seen : List Nat := []
    for (tag, b) in alts do
      unless seen.contains tag do joinReps sigs env joins b
      seen := tag :: seen
    if let some b := d then joinReps sigs env joins b
  | .ret _ | .unreachable | .missing _ => return

partial def body (env : Env) (joins : List Join) : Body → Gen Unit
  | .ret x => do
    let ctx ← read
    let mode := match ctx.sigs[ctx.self]!.ret with | some t => .uint t | none => .own
    let (a, env', _) ← operands env #[({ x with move := true }, mode)]
    let t ← fresh
    line s!"let t{t} = {a[0]!};"
    dropAll (ownedIn env')
    line s!"return t{t};"
  | .bind e b => do
    let ctx ← read
    let tail := if let .ret x := b then x.i == env.size else false
    match tail, e with
    | true, .fap f xs => do
      let some sig := ctx.sigs[f]? | throw "unknown function"
      unless sig.params.size = xs.size do throw "wrong number of arguments"
      let modes := xs.zip (sig.params.map .ofParam)
      -- The loop can only go on with references that the caller gave.
      if f = ctx.self && modes.all fun (x, m) =>
          m != .ref || (env[x.i]?.map fun l => l.borrowed && l.root.isNone).getD false then
        let (args, _, _) ← operands env modes
        let ts ← args.mapM fun a => do let t ← fresh; line s!"let t{t} = {a};"; pure t
        for t in ts, i in [0:ts.size] do line s!"v{i} = t{t};"
        modify fun st => { st with loops := true }
        line "continue 'top;"
      else tailCall env modes sig.ret fun a => s!"{ctx.path f}({list (#["m"] ++ a)})"
    | true, .ap x ys =>
      tailCall env ((ys.push x).map (·, .own)) none fun a => s!"m.apply({a.back!}, &mut *ManuallyDrop::new([{list a.pop}]))"
    | true, .force x => tailCall env #[(x, .own)] none fun a => s!"m.force({a[0]!})"
    | _, .proj i x => do
      let some l := env[x.i]? | throw "unbound variable"
      let root := if l.borrowed then l.root else some x.i
      let k := env.size
      if l.opened then
        line s!"let mut v{k} = o{k};"
        return ← body (env.push {}) joins b
      let parts := if l.owned && !env.any (fun l => l.live && l.root == some x.i) then
        ((opens x.i (.bind e b) k).filter fun ps => ps.any (!·.2.2)).getD #[] else #[]
      let fields := parts.map (·.2.1)
      if !parts.isEmpty && (List.range fields.size).all (fun i => !(fields.extract 0 i).contains fields[i]!) then
        let outs := list (parts.map (s!"mut o{·.1}"))
        if fields.size ≤ 8 then line s!"let [{outs}] = m.open{fields.size}(v{x.i}, [{list (fields.map toString)}]);"
        else
          line s!"let mut o = [const \{ Val::ERASED }; {fields.size}];"
          line s!"m.open_some(v{x.i}, &[{list (fields.map toString)}], &mut o);"
          line s!"let [{outs}] = o;"
        line s!"let mut v{k} = o{k};"
        return ← body ((env.set! x.i { l with live := false, opened := true }).push {}) joins b
      if l.live && l.rep.isNone && (l.borrowed || !x.move) && borrows root k b (k + 1) then
        line s!"let mut v{k} = m.ok(Val::field_ref({if l.borrowed then "" else "&"}v{x.i}, {i}));"
        let env := if x.move then env.set! x.i { l with live := false } else env
        body (env.push { borrowed := true, root }) joins b
      else body (← expr env e) joins b
    | _, _ => do body (← expr env e) joins b
  | .drop x b => do
    let some l := env[x]? | throw "unbound variable"
    if l.owned then line s!"m.done(v{x});"
    body (env.set! x { l with live := false }) joins b
  | .setField x i y b => do
    let ((y, env), x) := (← value env x y, x)
    line s!"m.ok(v{x}.set_field({i}, {y}));"
    body env joins b
  | .setScalar x w o n y b => do
    let ((y, env), x) := (← value env x y, x)
    line s!"m.ok(v{x}.set_scalar({w}, {o}, {n}, &{y}));"
    body env joins b
  | .setTag x t b => do
    unless (env[x]?.map (·.owned)).getD false do throw "updating a borrowed value"
    line s!"m.ok(v{x}.set_tag({t}));"
    body env joins b
  | .join n jp b => do
    let label ← fresh
    let depth := env.size
    let used := (usedBy (depth + n) (joins.map (·.used)) jp).below depth
    let names := (Array.range n).map fun i => s!"mut v{depth + i}"
    let reps ← modifyGet fun st => (st.joins.headD #[], { st with joins := st.joins.tail })
    unless reps.size = n do throw "a join point without types"
    line s!"let {tuple names}: {tuple (reps.map Rep.rust)} = 'j{label}: \{"
    body env ({ depth, reps, used, label } :: joins) b
    line "};"
    -- The jumps forget what is not used here.
    let env := env.mapIdx fun i l => if used.has i then l else { l with live := false }
    body (env ++ reps.map ({ rep := · })) joins jp
  | .jmp j ys => do
    let some j := joins[j]? | throw "unknown join point"
    unless ys.size = j.reps.size do throw "wrong number of arguments"
    let (args, env, drops) ← operands env (ys.zip (j.reps.map fun | some t => .uint t | none => .own))
    let t ← fresh
    line s!"let t{t} = {tuple args};"
    dropAll drops
    dropAll ((ownedIn env j.used).filter (· < j.depth))
    line s!"break 'j{j.label} t{t};"
  | .case x alts d => do
    let some l := env[x]? | throw "unbound variable"
    let scrutinee := if l.live && l.rep.isSome then s!"v{x}"
      else if l.live then s!"m.ok(v{x}.branch())" else "m.ok(Val::ERASED.branch())"
    line s!"match {scrutinee} \{"
    let mut seen : List Nat := []
    for (tag, b) in alts do
      unless seen.contains tag do
        line s!"{tag} => \{"
        body env joins b
        line "}"
      seen := tag :: seen
    line "_ => {"
    match d with
    | some b => body env joins b
    | none => line "m.stop(Trap::noAlternative)"
    line "}"
    line "}"
  | .unreachable => line "m.stop(Trap::unreachable)"
  | .missing s => line s!"m.missing({quote s})"
where
  /-- The value to write into a field of `x`. -/
  value (env : Env) (x : Nat) (y : Var) : Gen (String × Env) := do
    unless (env[x]?.map (·.owned)).getD false do throw "updating a borrowed value"
    let y := if y.i = x then { y with move := false } else y
    let (a, env, _) ← operands env #[(y, .own)]
    let t ← fresh
    line s!"let t{t} = {a[0]!};"
    return (s!"t{t}", env)

/-- A function, and the one that closures call instead, which takes its arguments from a list. -/
def function (ctx : Ctx) (name : Name) (f : Fn) (st : State) : String × State := Id.run do
  let sig := ctx.sigs[ctx.self]!
  let params := sig.params.mapIdx fun i (rep, borrowed) =>
    s!", mut v{i}: {if borrowed then "&'a Val" else Rep.rust rep}"
  let lifetime := if sig.params.any (·.2) then "<'a>" else ""
  let head := s!"/// {name}\npub fn f{ctx.self}{lifetime}(m: &mut Rt{String.join params.toList}) -> {Rep.rust sig.ret} \{\n"
  let env : Env := sig.params.map fun (rep, borrowed) => { rep, borrowed }
  let code := ((prune (.replicate f.arity none) [] f.body).run #[]).1
  let joins := ((joinReps ctx.sigs (sig.params.map (·.1)) [] code).run #[]).2
  let joins := joins.toList.map (·.map (·.getD none))
  let (r, st) := ((body env [] code).run ctx).run { st with out := "", next := 0, loops := false, joins } |>.run
  let code := match r with
    | .ok () => if st.loops then "'top: loop {\n" ++ st.out ++ "}\n" else st.out
    | .error e => s!"m.missing({quote s!"{name}: {e}"})\n"
  let args := sig.params.mapIdx fun i (rep, borrowed) =>
    match rep with
    | some _ => s!", a{i}"
    | none => if borrowed then s!", a{i}" else s!", take(a{i})"
  let numbers := sig.params.mapIdx fun i (rep, _) =>
    match rep with
    | some t => s!"let a{i} = \{ let n = m.ok(a{i}.uint({tyName t})); m.done(take(a{i})); n };\n"
    | none => ""
  let frees := sig.params.mapIdx fun i (_, borrowed) => if borrowed then s!"m.done(take(a{i}));\n" else ""
  let call := s!"f{ctx.self}(m{String.join args.toList})"
  let result := match sig.ret with
    | some t => s!"Val::num({tyName t}, {call})"
    | none => call
  let slots := list ((Array.range sig.params.size).map (s!"a{·}"))
  let entry := s!"pub fn e{ctx.self}(m: &mut Rt, a: &mut [Val]) -> Val \{
let [{slots}] = a else \{ m.stop(Trap::arityMismatch) };
{String.join numbers.toList}let r = {result};
{String.join frees.toList}r
}\n"
  return (head ++ code ++ "}\n" ++ (if ctx.closed then entry else ""), st)

def signatures (prog : Program) (names : Array Name) (decl? : Name → Option Lean.IR.Decl) : Array Sig :=
  prog.mapIdx fun i f =>
    let plain : Sig := { params := .replicate f.arity (none, false) }
    -- Functions that were added to the program have no types.
    match (names[i]?.bind decl?).map Sig.ofDecl with
    | some s => if s.params.size = f.arity then s else plain
    | none => plain

def header : String := "// Written by LeanMachine/ToRust.lean.
#![forbid(unsafe_code)]
#![allow(unused, unreachable_code, non_snake_case)]
use lean_machine::rt::*;
use std::mem::take;

"

/-- The functions that closures refer to. -/
partial def closed (b : Body) (acc : Std.HashSet FnId) : Std.HashSet FnId :=
  match b with
  | .bind e b => closed b (if let .pap f _ := e then acc.insert f else acc)
  | .drop _ b | .setTag _ _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b => closed b acc
  | .join _ j b => closed b (closed j acc)
  | .case _ alts d =>
    let acc := alts.foldl (fun s a => closed a.2 s) acc
    match d with | some b => closed b acc | none => acc
  | _ => acc

/-- The given functions, and the tables that the runtime needs for them. `lits` is the number of
literals before these. -/
def part (prog : Program) (names : Array Name) (sigs : Array Sig) (closures : Std.HashSet FnId)
    (home : Array Nat) (fs : Array FnId) (lits : Nat) : String × Nat := Id.run do
  let mut out := ""
  let mut st : State := { before := lits }
  for i in fs do
    let ctx := { self := i, sigs, home, closed := closures.contains i }
    let (code, st') := function ctx (names[i]?.getD `unknown) prog[i]! st
    out := out ++ code
    st := st'
  for (p, n) in st.prims, i in [0:st.prims.size] do out := out ++ primFn i p n
  out := out ++ "pub static PART: Part = Part {\nfns: &[\n"
  for i in fs do
    if closures.contains i then out := out ++ s!"({i}, {prog[i]!.arity}, e{i}),\n"
  out := out ++ "],\nlits: &[\n"
  for l in st.lits do out := out ++ l ++ ",\n"
  return (out ++ "],\n};\n", lits + st.lits.size)

def mainFn (n : Nat) (parts : Array String) (start : String) : String :=
  s!"static PARTS: [&Part; {parts.size}] = [{list (parts.map ("&" ++ ·))}];\nfn main() \{\nmain_({n}, &PARTS, {start})\n}\n"

/-- A whole program. It applies function `start` to its input. -/
def program (prog : Program) (names : Array Name) (decl? : Name → Option Lean.IR.Decl) (start : FnId) :
    String :=
  let closures := prog.foldl (fun s f => closed f.body s) {start}
  let (code, _) := part prog names (signatures prog names decl?) closures #[] (Array.range prog.size) 0
  header ++ code ++ mainFn prog.size #["PART"] s!"e{start}"

/-! ## Programs too large for one crate

Crates cannot refer to each other in circles. So functions that call each other are kept together,
and every crate only refers to crates of lower levels. -/

/-- The functions that `b` calls directly, and the size of `b`. Closures refer to functions by
number, so they don't count. -/
partial def calls (b : Body) (acc : Array FnId × Nat) : Array FnId × Nat :=
  let acc := (acc.1, acc.2 + 1)
  match b with
  | .bind e b => calls b <| match e with
    | .fap f _ | .const f => (acc.1.push f, acc.2)
    | _ => acc
  | .drop _ b | .setTag _ _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b => calls b acc
  | .join _ j b => calls b (calls j acc)
  | .case _ alts d =>
    let acc := alts.foldl (fun s a => calls a.2 s) acc
    match d with | some b => calls b acc | none => acc
  | _ => acc

/-- The groups of functions that call each other, each after those that it calls. This is
Tarjan's algorithm, without recursion. -/
def groups (edges : Array (Array FnId)) : Array (Array FnId) := Id.run do
  let n := edges.size
  let mut index : Array Nat := .replicate n 0  -- 0: not visited yet
  let mut low : Array Nat := .replicate n 0
  let mut open_ : Array Bool := .replicate n false
  let mut next := 1
  let mut stack : Array FnId := #[]
  let mut out := #[]
  for root in [0:n] do
    if index[root]! ≠ 0 then continue
    -- Functions being visited, with the position of the next edge.
    let mut path : Array (FnId × Nat) := #[(root, 0)]
    while !path.isEmpty do
      let (v, k) := path.back!
      if k = 0 then
        index := index.set! v next; low := low.set! v next; next := next + 1
        stack := stack.push v; open_ := open_.set! v true
      if k < edges[v]!.size then
        path := path.set! (path.size - 1) (v, k + 1)
        let w := edges[v]![k]!
        if index[w]! = 0 then path := path.push (w, 0)
        else if open_[w]! then low := low.modify v (min · index[w]!)
      else
        path := path.pop
        if let some (u, _) := path.back? then low := low.modify u (min · low[v]!)
        if low[v]! = index[v]! then
          let mut g := #[]
          repeat
            let w := stack.back!
            stack := stack.pop
            open_ := open_.set! w false
            g := g.push w
            if w = v then break
          out := out.push g
  return out

structure Plan where
  /-- The functions of each crate. -/
  crates : Array (Array FnId)
  home : Array Nat
  /-- The crates that each one refers to. -/
  uses : Array (Array Nat)
  /-- The size of each crate, and of the largest group of functions that has to stay together. -/
  sizes : Array Nat
  largest : Nat × Nat
  level : Array Nat

/-- Crates of at most about `limit` instructions. Each has a level, and refers only to crates of
lower levels, so that those of one level can be compiled at the same time. `module` is the position
of the module that a function comes from: crates should have what belongs together. -/
def plan (prog : Program) (module : FnId → Nat) (limit : Nat) : Plan := Id.run do
  let found := prog.map fun f => calls f.body (#[], 0)
  let edges := found.map (·.1)
  let gs := groups edges
  let size (g : Array FnId) : Nat := g.foldl (fun s f => s + found[f]!.2 + 5) 0
  let mut crates : Array (Array FnId) := #[]
  let mut sizes := #[]
  let mut level := #[]
  let mut home : Array Nat := .replicate prog.size 0
  -- The crates of each level that have room, with the module of the last function in each.
  let mut room : Array (Array (Nat × Nat)) := #[]
  for g in gs do
    let n := size g
    let m := g.foldl (fun p f => max p (module f)) 0
    -- The crates of the highest level that this group refers to.
    let mut top := 0
    let mut below : Array Nat := #[]
    for f in g do
      for c in edges[f]! do
        if g.contains c then continue
        let k := home[c]!
        if below.isEmpty || level[k]! > top then top := level[k]!; below := #[k]
        else if level[k]! = top && !below.contains k then below := below.push k
    let mut k := crates.size
    if below.size = 1 && sizes[below[0]!]! + n ≤ limit then k := below[0]!
    else
      let l := if below.isEmpty then 0 else top + 1
      while room.size ≤ l do room := room.push #[]
      -- Prefer a crate with functions of a module nearby.
      let distance (x : Nat × Nat) : Nat := if x.2 ≤ m then m - x.2 else x.2 - m
      let open_ := room[l]!.filter fun x => sizes[x.1]! + n ≤ limit
      let best := open_.foldl (init := none) fun (b : Option (Nat × Nat)) x =>
        match b with | some y => if distance x < distance y then some x else b | none => some x
      let best := if open_.size < 4 then best.filter (distance · < 20) else best
      match best with
      | some (c, _) =>
        k := c
        room := room.set! l (open_.map fun x => if x.1 = c then (c, m) else x)
      | none =>
        crates := crates.push #[]; sizes := sizes.push 0; level := level.push l
        room := room.set! l (open_.push (k, m))
    crates := crates.modify k (· ++ g)
    sizes := sizes.modify k (· + n)
    for f in g do home := home.set! f k
  let uses := crates.mapIdx fun k fs =>
    let all : Std.TreeSet Nat := fs.foldl (fun s f => edges[f]!.foldl (fun s c => s.insert home[c]!) s) {}
    all.toArray.filter (· ≠ k)
  let largest := gs.foldl (fun m g => if size g > m.2 then (g.size, size g) else m) (0, 0)
  return { crates, home, uses, sizes, largest, level }

/-- The size of the crates that have to be compiled one after the other, at least. -/
def Plan.path (p : Plan) : Nat := Id.run do
  let order := (Array.range p.crates.size).qsort fun a b => p.level[a]! < p.level[b]!
  let mut ends : Array Nat := .replicate p.crates.size 0
  for k in order do
    ends := ends.set! k (p.sizes[k]! + p.uses[k]!.foldl (fun m u => max m ends[u]!) 0)
  return ends.foldl max 0

/-- Writes a program as a Cargo package, with one more package for each crate of the plan. `runtime`
is the path of the runtime's package. Closures of the functions in `table` are part of the input. -/
def writeCrates (dir : System.FilePath) (runtime : String) (prog : Program) (names : Array Name)
    (decl? : Name → Option Lean.IR.Decl) (start : FnId) (table : Array FnId) (p : Plan) : IO Unit := do
  let sigs := signatures prog names decl?
  let closures := prog.foldl (fun s f => closed f.body s) (.ofArray (table.push start))
  let manifest (name : String) (uses : Array Nat) (up : String) : String :=
    s!"[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\n" ++
    s!"lean-machine = \{ path = \"{runtime}\", features = [\"threads\"] }\n" ++
    String.join (uses.toList.map fun k => s!"c{k} = \{ path = \"{up}c{k}\" }\n")
  let mut lits := 0
  for fs in p.crates, k in [0:p.crates.size] do
    let at_ := dir / s!"c{k}"
    IO.FS.createDirAll (at_ / "src")
    let (code, lits') := part prog names sigs closures p.home fs lits
    lits := lits'
    write (at_ / "src" / "lib.rs") (header ++ code)
    write (at_ / "Cargo.toml") (manifest s!"c{k}" p.uses[k]! "../")
  let all := Array.range p.crates.size
  IO.FS.createDirAll (dir / "src")
  write (dir / "Cargo.toml") <| manifest "program" all "" ++
    "[workspace]\n[profile.release]\npanic = \"abort\"\n"
  write (dir / "src" / "main.rs") <| header ++
    mainFn prog.size (all.map fun k => s!"c{k}::PART") s!"c{p.home[start]!}::e{start}"
where
  /-- Cargo compiles again what has been written, so leave a file that is right already. -/
  write (path : System.FilePath) (text : String) : IO Unit := do
    if ← path.pathExists then
      if (← IO.FS.readFile path) == text then return
    IO.FS.writeFile path text

end LeanMachine.ToRust
