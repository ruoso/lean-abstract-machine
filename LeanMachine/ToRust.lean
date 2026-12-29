import LeanMachine.FromIR
import LeanMachine.Types

/-!
# Translation to Rust

Writes a core program as a Rust program, which uses the runtime in `rust/src/rt.rs`. The Rust
compiler makes machine code of it, so nothing interprets it any more.

* Every function of the program becomes a Rust function, without `unsafe`. The operations are
  those of the interpreter in Rust, with the same checks.
* The types in Lean's IR say which values are fixed-width numbers. Those are Rust numbers here,
  and only become values of the machine where they have to.
* A function whose result has a type in Lean with few fields returns them as a Rust struct, which
  needs no memory. Where it has to be an object after all, one is made, with the allocation number
  that it would have had. The same goes for a constructor in a variable that is only taken apart.
* Parameters without content, such as types, proofs and the state of the world, are left out.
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

/-- How Rust holds a value. -/
inductive Rep where
  /-- As a `Val`. -/
  | val
  /-- As a number of this type. -/
  | num (t : IntTy)
  /-- Not at all: it is erased. -/
  | unit
  /-- As an `Out<n>`: a constructor without scalars, of which at most `n` fields are needed. -/
  | out (n : Nat)
  /-- As a reference to a `Val` that the caller holds, or that stays until the program ends. Only
  results and parameters of join points are like this: for other bindings see `Local.borrowed`. -/
  | ref
  deriving BEq, Inhabited

def Rep.ofInt : Option IntTy → Rep
  | some t => .num t
  | none => .val

structure Sig where
  /-- The parameters, and whether each is borrowed. -/
  params : Array (Rep × Bool)
  ret : Rep := .val
  /-- If it returns a reference, the parameters that this can come from, by bit. -/
  from_ : Nat := 0
  deriving Inhabited

def Sig.ofDecl (d : Lean.IR.Decl) : Sig where
  params := d.params.map fun p =>
    if FromIR.isPassed p then
      let rep := .ofInt (FromIR.intTy? p.ty)
      (rep, p.borrow && rep == .val)
    else (.unit, false)
  ret := if d.params.isEmpty then .val else .ofInt (FromIR.intTy? d.resultType)

def Rep.rust : Rep → String
  | .val => "Val" | .num _ => "u64" | .unit => "()" | .out n => s!"Out<{n}>" | .ref => "B"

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
def primRep : Prim → Option IntTy
  | .uintBin t _ | .uintNot t | .uintNeg t | .uintLog2 t | .uintOfNat t | .uintCast _ t
  | .sintBin t _ | .sintOfInt t => some t
  | .natCmp _ | .intCmp _ | .uintCmp .. | .sintCmp .. | .floatCmp _ | .floatIsNaN | .floatIsInf
  | .boolAnd | .boolOr | .nameEq | .exprEq _ | .strEq | .strLt | .strCompare | .strAtEnd | .strIsValidPos
  | .strGetByte _ | .strMemEq | .bytesGet _ | .bytesGetD | .bytesValid => some .u8
  | .strGet | .strGetFast | .mixHash32 | .float32ToBits => some .u32
  | .mixHash | .firstScalar | .strHash | .floatToBits | .floatToU64 => some .u64
  | .arrUSize => some .usize
  | _ => none

/-- The operands that have to be fixed-width numbers. The others are values of any kind. -/
def primParams (p : Prim) (n : Nat) : Array (Option IntTy) :=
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

/-- The operations that mostly take a few instructions, those on small numbers: what to call
instead, which has only that case where it is used. Their functions are always put where they are
used, so that their operands can stay in registers. The compiler otherwise often leaves them as
calls, which pass every operand through memory. -/
def fast : Prim → Option String
  | .natBin op => some s!"fast_nat_bin({constant op}, x0, x1)"
  | .natCmp op => some s!"fast_nat_cmp({constant op}, x0, x1)"
  | .uintBin t op => some s!"fast_uint_bin({tyName t}, {constant op}, x0, x1)"
  | .uintCmp _ op => some s!"fast_uint_cmp({constant op}, x0, x1)"
  | .uintCast _ t => some s!"fast_uint_cast({tyName t}, x0)"
  | .uintToNat _ => some "fast_uint_to_nat(x0)"
  | .mixHash => some "fast_mix_hash(x0, x1)"
  | .mixHash32 => some "fast_mix_hash32(x0, x1)"
  | .sintCmp t op => some s!"fast_sint_cmp({tyName t}, {constant op}, x0, x1)"
  | .sintBin t op => some s!"fast_sint_bin({tyName t}, {constant op}, x0, x1)"
  | .firstScalar => some "fast_first_scalar(x0)"
  | _ => none

/-- A Rust function for one operation. The compiler sees which one it is, and so makes no more
code than that operation needs. -/
def primFn (id : Nat) (p : Prim) (n : Nat) : String :=
  let own := consumes p
  let reps := (primParams p n).extract 0 n
  let params := reps.mapIdx fun i r => s!"x{i}: {if r.isSome then "u64" else if own then "Val" else "B<'_>"}"
  let args := reps.mapIdx fun i r =>
    match r with
    | some t => if own then s!"Val::num({tyName t}, x{i})" else s!"B::R(&num({tyName t}, x{i}))"
    | none => s!"x{i}"
  let args := ", ".intercalate args.toList
  let call :=
    if own then s!"consume({constant p}, [{args}])"
    else if n = 0 || n > 3 then s!"look({constant p}, &[{args}])"
    else s!"look{n}({constant p}, {args})"
  let (ret, call) := match primRep p with
    | some t => ("u64", s!"uint({tyName t}, {call})")
    | none => ("Val", call)
  let (inline, call) := match fast p with
    | some f => ("#[inline(always)]", f)
    | none => ("#[inline]", call)
  s!"{inline}\nfn p{id}({", ".intercalate params.toList}) -> Res<{ret}> \{\n{call}\n}\n"

def sysRep : Sys → Option IntTy
  | .addr => some .usize
  | .initializing | .threadState | .isShared => some .u8
  | _ => none

/-- The operations with a function of their own, which only borrows the first operand. -/
def sysFn : Sys → Option String
  | .addr => some "addr" | .getRef => some "get_ref" | .takeRef => some "take_ref"
  | .setRef => some "set_ref" | .swapRef => some "swap_ref" | .isShared => some "is_shared"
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
  rep : Rep := .val
  /-- The tag, if it is a constructor without fields or scalars. -/
  enum : Option Nat := none
  /-- It is a reference to a value that something else holds: the caller, or `root`. -/
  borrowed : Bool := false
  /-- The binding that has to stay for as long as this reference is used. -/
  root : Option Nat := none
  /-- It still has its value. -/
  live : Bool := true
  /-- It is gone, and the fields that the code reads from it are in variables of their own. -/
  opened : Bool := false
  /-- Borrowed, and its constructor has been read into `h{i}`, so that reading its fields and
  scalars need not read it again. -/
  view : Bool := false
  deriving Inhabited

def Local.owned (l : Local) : Bool :=
  l.live && !l.borrowed && match l.rep with | .val | .out _ => true | _ => false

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

/-- Whether the code replaces field `i` of `x` before anything could read it, or forgets `x`: then
reading that field can take it out of `x`. A program that changes a constructor in place reads a
field, changes it and puts it back; if the field stayed in `x` too, something else would refer to it,
and the change would copy it. -/
partial def refilled (x i depth : Nat) (joins : List (Nat × Nat × Body)) : Body → Bool
  | .bind e b =>
    let go := refilled x i (depth + 1) joins b
    match e with
    | .proj j v => (v.i != x || j != i) && go
    | .getScalar _ _ _ _ | .getFloat _ _ _ => go
    -- It only asks whether something else refers to `x`, which taking a field doesn't change.
    | .sys .isShared _ => go
    | _ => !(exprUses e).any (·.i == x) && go
  | .drop z b => z == x || refilled x i depth joins b
  | .setField z j v b => v.i != x && ((z == x && j == i) || refilled x i depth joins b)
  | .setScalar _ _ _ _ v b => v.i != x && refilled x i depth joins b
  | .setTag _ _ b => refilled x i depth joins b
  | .case _ alts dflt => alts.all (refilled x i depth joins ·.2) && dflt.all (refilled x i depth joins)
  | .join arity jp b => refilled x i depth ((depth, arity, jp) :: joins) b
  -- At a join point declared here, `x` is either gone, still there, or one of its parameters.
  | .jmp j ys =>
    match joins.drop j with
    | (d, arity, jp) :: rest =>
      match (List.range ys.size).filter (fun p => ys[p]!.i == x) with
      | [] => x ≥ d || refilled x i (d + arity) rest jp
      | [p] => (x ≥ d || ys[p]!.move) && refilled (d + p) i (d + arity) rest jp
      | _ => false
    | [] => false
  | .ret v => v.i != x
  | .unreachable | .missing _ => true

/-- How code uses a value that it only takes apart. -/
structure Use where
  /-- The number of fields it needs. -/
  fields : Nat := 0
  /-- Whether it returns the value, or jumps to code that does. -/
  kept : Bool := false

def Use.or (a b : Use) : Use := { fields := max a.fields b.fields, kept := a.kept || b.kept }

/-- The uses of a join point's parameters, each computed only if something asks for it: join points
can be nested deeply. -/
abbrev Uses := Array (Thunk (Option Use))

/-- How the code uses binding `y`, or `none` if it needs an object: it can be held as an `Out` if
the function returns one, and has the given uses of the parameters of its join points. -/
partial def takesApart (ret : Rep) (y : Nat) (b : Body) (depth : Nat) (joins : List Uses)
    (use : Use := {}) : Option Use :=
  let has (xs : Array Var) : Bool := xs.any (·.i == y)
  match b with
  | .ret v =>
    if v.i != y then some use
    else match ret with | .out n => some (use.or { fields := n, kept := true }) | _ => none
  | .bind e b =>
    match e with
    | .proj i v => takesApart ret y b (depth + 1) joins (if v.i == y then use.or { fields := i + 1 } else use)
    | _ => if has (exprUses e) then none else takesApart ret y b (depth + 1) joins use
  | .drop _ b => takesApart ret y b depth joins use
  | .setField z _ v b | .setScalar z _ _ _ v b => if z == y || v.i == y then none else takesApart ret y b depth joins use
  | .setTag z _ b => if z == y then none else takesApart ret y b depth joins use
  | .join n j b => do
    let uses := (Array.range n).map fun i => .mk fun _ => takesApart ret (depth + i) j (depth + n) joins
    takesApart ret y b depth (uses :: joins) (← takesApart ret y j (depth + n) joins use)
  | .jmp j ys => (ys.zipIdx).foldlM (init := use) fun use (v, k) =>
    if v.i == y then return use.or (← (joins[j]?.bind (·[k]?)).bind (·.get)) else return use
  | .case _ alts d => do
    let use ← alts.foldlM (fun use a => takesApart ret y a.2 depth joins use) use
    match d with | some b => takesApart ret y b depth joins use | none => return use
  | .unreachable | .missing _ => some use

/-- The uses of a join point's parameters. -/
def joinUses (ret : Rep) (n : Nat) (jp : Body) (depth : Nat) (joins : List Uses) : Uses :=
  (Array.range n).map fun i => .mk fun _ => takesApart ret (depth + i) jp (depth + n) joins

/-- The largest `Out` that the runtime has. -/
def maxOut : Nat := 3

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

/-- What is known of a binding, to find functions that can return references. -/
structure Origin where
  /-- If it is a reference to something that outlives the call, the parameters that it can come from.
  This must hold only if `body` makes it `borrowed`, without a `root`. -/
  lasts : Option Vars := none
  /-- It is a constructor without fields. -/
  enum : Bool := false
  deriving Inhabited

def orOrigin (a b : Option Vars) : Option Vars := do return (← a) ||| (← b)

/-- Finds the origin of the parameters of all join points, in the order of `joinReps`, and of the
result. -/
partial def origins (sigs : Array Sig) (env : Array Origin) (joins : List Nat) (b : Body) :
    StateM (Array (Array (Option Vars)) × Option Vars) Unit := do
  let of (x : Var) : Option Vars := (env[x.i]?.getD {}).lasts
  match b with
  | .bind e b =>
    let lasts : Option Vars := match e with
      | .lit v => match literal v with | .ok (.inr _) => some 0 | _ => none
      | .const _ => some 0
      | .proj _ x | .prim (.arrGet _) #[x, _] => of x
      | .arrGetD d x _ => if (env[d.i]?.getD {}).enum then of x else orOrigin (of d) (of x)
      | .fap f xs =>
        match sigs[f]? with
        | some { ret := .ref, from_, .. } =>
          (Array.range xs.size).foldl (init := some 0) fun o i => if from_.testBit i then orOrigin o (of xs[i]!) else o
        | _ => none
      | _ => none
    let enum := match e with | .lit (.ctor _ #[] ⟨#[]⟩ 0) => true | _ => false
    let k := env.size
    origins sigs (env.push { lasts := if lasts.isSome && borrows none k b (k + 1) then lasts else none, enum }) joins b
  | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => origins sigs env joins b
  | .join n jp b =>
    let i ← modifyGet fun (s, r) => (s.size, s.push (.replicate n (some 0)), r)
    origins sigs env (i :: joins) b
    let k := env.size
    modify fun (s, r) => (s.modify i (·.mapIdx fun j o => if o.isSome && borrows none (k + j) jp (k + n) then o else none), r)
    origins sigs (env ++ (← get).1[i]!.map ({ lasts := · })) joins jp
  | .jmp j ys =>
    let some i := joins[j]? | return
    modify fun (s, r) => (s.modify i (·.mapIdx fun k o => orOrigin o (ys[k]?.bind of)), r)
  | .case _ alts d => do
    let mut seen : List Nat := []
    for (tag, b) in alts do
      unless seen.contains tag do origins sigs env joins b
      seen := tag :: seen
    if let some b := d then origins sigs env joins b
  | .ret x => modify fun (s, r) => (s, orOrigin r (of x))
  | .unreachable | .missing _ => return

def Sig.origins (sigs : Array Sig) (sig : Sig) (code : Body) : Array (Array (Option Vars)) × Option Vars :=
  let env := sig.params.mapIdx fun i (_, borrowed) => { lasts := if borrowed then some (1 <<< i) else none }
  ((ToRust.origins sigs env [] code).run (#[], some 0)).2

structure Join where
  depth : Nat
  /-- How its parameters are held. -/
  reps : Array Rep
  /-- What the code there uses. -/
  used : Vars
  uses : Uses
  label : Nat

structure Ctx where
  self : FnId
  sigs : Array Sig
  /-- Whether there are closures of this function. -/
  closed : Bool := true
  /-- The crate that has each function. Empty if there is only one. -/
  home : Array Nat := #[]
  /-- The number of each function in the program's text: see `numbers`. -/
  ids : Array Nat := #[]
  deriving Inhabited

/-- A number below `2 ^ 32` for each function, from its name. With its position, one new function would
change the text of all crates, and Cargo would compile all of them again. -/
def numbers (names : Array Name) : Array Nat := Id.run do
  let mut seen : Std.HashSet UInt32 := {}
  let mut out := .emptyWithCapacity names.size
  for n in names do
    let mut h := n.hash
    -- Among half a million functions, about thirty have to try again.
    while seen.contains h.toUInt32 do h := mixHash h 1
    seen := seen.insert h.toUInt32
    out := out.push h.toUInt32.toNat
  return out

def Ctx.id (c : Ctx) (f : FnId) : Nat := c.ids[f]?.getD 0

/-- How this function refers to another one, or with the letter `K`, to the place for its value. -/
def Ctx.path (c : Ctx) (f : FnId) (letter : String := "f") : String :=
  let there := c.home[f]?.getD 0
  if there == c.home[c.self]?.getD 0 then s!"{letter}{c.id f}" else s!"c{there}::{letter}{c.id f}"

structure State where
  out : String := ""
  /-- Code for the literals that need memory. -/
  lits : Array String := #[]
  /-- The functions that closures are made of. -/
  closures : Array FnId := #[]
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
  | ref | own | uint (t : IntTy) | unit | out (n : Nat)
  deriving BEq

def Mode.ofParam : Rep × Bool → Mode
  | (.num t, _) => .uint t
  | (.unit, _) => .unit
  | (.out n, _) => .out n
  | (.ref, _) => .ref
  | (.val, true) => .ref
  | (.val, false) => .own

/-- How to give a value to something that holds it like this. -/
def Rep.mode : Rep → Mode := fun r => .ofParam (r, false)

def boxed (x : Nat) : Rep → String
  | .num t => s!"Val::num({tyName t}, v{x})"
  | .unit => "Val::ERASED"
  | .val | .out _ | .ref => s!"v{x}"

def list (xs : Array String) : String := ", ".intercalate xs.toList
def tuple (xs : Array String) : String := "(" ++ String.join (xs.toList.map (· ++ ", ")) ++ ")"

/-- The name of field `i` of binding `x`, if that is held as an `Out`. -/
def part_ (x i : Nat) : String := s!"v{x}_{i}"

/-- What a binding looks like where it gets its value. -/
def pattern (x : Nat) : Rep → String
  | .out n => s!"Out \{ kind: mut k{x}, len: mut l{x}, id: mut i{x}, f: [{list ((Array.range n).map (s!"mut {part_ x ·}"))}] }"
  | _ => s!"mut v{x}"

def dropAll (env : Env) (xs : Array Nat) : Gen Unit := xs.forM fun x =>
  match (env[x]?.map (·.rep)).getD .val with
  | .out n => (List.range n).forM fun i => line s!"m.done({part_ x i});"
  | _ => line s!"m.done(v{x});"

/-- A copy of what binding `l` holds, shown as `shown`: a reference gives the value. -/
def copy (shown : String) (l : Local) : String :=
  if l.borrowed then s!"{shown}.val()" else s!"{shown}.clone()"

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
    let simple := l.live && l.rep == .val
    if l.live && l.rep matches .out _ && !(mode matches .out _) then throw "this constructor is not an object"
    let s ← match mode with
      | .uint t =>
        if l.live && l.rep == .num t then pure s!"v{x.i}"
        else do
          let t' ← fresh
          line s!"let t{t'} = m.ok(({shown}).uint({tyName t}));"
          pure s!"t{t'}"
      | .unit => pure ""
      | .out n =>
        match l.enum, l.rep with
        | some t, _ => pure s!"Out \{ kind: {t}, len: 0, id: 0, f: [const \{ Val::ERASED }; {n}] }"
        | none, .out k =>
          let moved := last && !later
          let fs := (Array.range n).map fun i =>
            if i ≥ k then "Val::ERASED" else if moved then part_ x.i i else s!"{part_ x.i i}.clone()"
          if moved then (List.range (k - n)).forM fun i => line s!"m.done({part_ x.i (n + i)});"
          pure s!"Out \{ kind: k{x.i}, len: l{x.i}, id: i{x.i}, f: [{list fs}] }"
        | none, _ => do
          let t ← fresh
          line s!"let t{t}: Out<{n}> = m.out({if l.owned && last && !later then shown else copy shown l});"
          pure s!"t{t}"
      | .ref => pure (if simple && l.borrowed then shown else s!"B::R(&{shown})")
      | .own =>
        if !simple then pure shown
        -- A reference in the same expression still needs the value.
        else if l.owned && last && !xs.any fun (y, m) => y.i == x.i && m == .ref then
          if later then pure s!"{shown}.clone()" else pure shown
        else pure (copy shown l)
    out := out.push s
    if last && !later then
      let given := s == s!"v{x.i}" || (mode matches .out _)
      if l.owned && !given then drops := drops.push x.i
      env' := env'.set! x.i { l with live := false }
  return (out, env', drops)

def ownedIn (env : Env) (keep : Vars := 0) : Array Nat :=
  (Array.range env.size).filter fun i => env[i]!.owned && !keep.has i

/-- From one representation to another. -/
def convert (e : String) (src dst : Rep) : Gen String := do
  if src == dst then return e
  if dst == .ref then throw "a reference to a value that does not stay"
  let k ← fresh
  -- A reference is copied in the same statement: it can be into a temporary of the call.
  line s!"let t{k} = {e}{if src == .ref then ".val()" else ""};"
  let boxed := match src with
    | .num s => s!"Val::num({tyName s}, t{k})"
    | .unit => "Val::ERASED"
    | .out _ => s!"m.close(t{k})"
    | .val => s!"t{k}"
    | .ref => s!"t{k}"
  match src, dst with
  | _, .val => return boxed
  | .out n, .out k' => return s!"m.fit::<{n}, {k'}>(t{k})"
  | _, _ =>
    let j ← fresh
    line s!"let t{j} = {boxed};"
    match dst with
    | .num t => return s!"m.ok(t{j}.uint({tyName t}))"
    | .out n => return s!"m.out::<{n}>(t{j})"
    | _ => return "()"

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
    else names := names.push (if mode == .unit then "" else a)
  let gone (i : Nat) : Bool := args.any (· == s!"v{i}") && env[i]!.owned
  dropAll env ((ownedIn env refs).filter (!gone ·))
  let _ := env'
  giveBack (call names) rep

/-- A call of function `f`, with an argument for each parameter, or `""` for one that is erased. A
borrowed one is given as one word, which a register holds. -/
def call (ctx : Ctx) (f : FnId) (args : Array String) : String :=
  s!"{ctx.path f}({list (#["m"] ++ args.filter (· ≠ ""))})"

/-- Apply the last argument to the others. -/
def apply (rep : Rep) (args : Array String) : String :=
  let f := match rep with | .out n => s!"m.apply_out::<{n}>" | _ => "m.apply"
  s!"{f}({args.back!}, &mut *ManuallyDrop::new([{list args.pop}]))"

def bindTo (k : Nat) (e : String) : Gen Unit := line s!"let mut v{k} = {e};"

/-- How to hold what `e` gives, in `depth + 1` bindings of which it is the last. `b` is the code after
it. A constructor is an object only if that needs one. -/
def bindRep (sigs : Array Sig) (ret : Rep) (joins : List Uses) (e : Core.Expr) (b : Body) (depth : Nat) : Rep :=
  let use := fun (_ : Unit) => takesApart ret depth b (depth + 1) joins
  match e with
  | .lit (.uint t _) | .getScalar t .. | .unbox t _ => .num t
  | .lit .erased => .unit
  | .prim p _ => .ofInt (primRep p)
  | .sys op _ => .ofInt (sysRep op)
  | .thread => .num .u64
  | .ctor tag xs scalars =>
    -- The fields that the code after it needs are all that there are.
    match use () with
    | some u => if scalars = 0 && 0 < xs.size && xs.size ≤ maxOut && u.fields ≤ maxOut && tag < 2 ^ 16 then .out (max xs.size u.fields) else .val
    | none => .val
  | .fap f _ =>
    match (sigs[f]?.map (·.ret)).getD .val with
    | .out n => if (use ()).any (fun u => u.fields ≤ n) then .out n else .val
    | .ref => .val
    | r => r
  | .ap .. =>
    match use () with
    | some u => if u.fields ≤ maxOut then .out (max 1 u.fields) else .val
    | none => .val
  | _ => .val

/-- What has to stay for a reference into what `x` holds (see `Local.root`), if there can be one.
`lasts` says whether the code that follows allows it. -/
def within (env : Env) (x : Var) (lasts : Option Nat → Bool) : Option (Option Nat) := do
  let l ← env[x.i]?
  let root := if l.borrowed then l.root else some x.i
  guard (l.live && l.rep == .val && (l.borrowed || !x.move) && lasts root)
  return root

/-- What has to stay for the reference that a function returns, if there can be one after the call. -/
def comesFrom (env : Env) (sig : Sig) (xs : Array Var) : Option (Option Nat) := do
  let mut root := none
  for x in xs, i in [0:xs.size] do
    if sig.from_.testBit i then
      let r ← within env x fun _ => true
      if let some r := r then
        guard (root.all (· == r))
        root := some r
  return root

/-- The scalars that the code writes right after it makes the constructor bound to `k`, which has `n`
fields, if they are numbers of their width: each as its byte offset, width and variable. Then the
code after them. -/
partial def scalarWrites (env : Env) (n k : Nat) : Body → Array (Nat × Nat × Var × IntTy) × Body
  | b@(.setScalar x word offset width y rest) =>
    match env[y.i]? with
    | some { rep := .num t, live := true, .. } =>
      if x == k && word ≥ n && t.bytes == width then
        let (ws, after) := scalarWrites env n k rest
        (#[((word - n) * 8 + offset, width, y, t)] ++ ws, after)
      else (#[], b)
    | _ => (#[], b)
  | b => (#[], b)

/-- An expression other than a call at the end of the function. It becomes the next binding, which is
held as `rep`. `lasts` says whether that can be a reference into something with the given root. -/
def expr (env : Env) (e : Core.Expr) (rep : Rep) (lasts : Option Nat → Bool) : Gen Env := do
  let ctx ← read
  let k := env.size
  let simple (xs : Array Var) (mode : Mode) (rep : Rep) (f : Array String → String) : Gen Env := do
    let (args, env, drops) ← operands env (xs.map (·, mode))
    bindTo k (f args)
    dropAll env drops
    return env.push { rep }
  let viewed (x : Var) : Bool := (env[x.i]?.map (·.view)).getD false
  -- A value that stays until the program ends.
  let forever (s : String) : Gen Env := do
    if lasts none then bindTo k s; return env.push { borrowed := true }
    else bindTo k s!"{s}.val()"; return env.push {}
  match e with
  | .lit (.uint t n) => bindTo k s!"{n}u64"; return env.push { rep := .num t }
  | .lit .erased => return env.push { rep := .unit }
  | .lit v =>
    match literal v with
    | .ok (.inl s) => bindTo k s
    | .ok (.inr s) =>
      let i := (← get).lits.size
      modify fun st => { st with lits := st.lits.push s }
      return ← forever s!"m.lit(&L[{i}])"
    | .error e => throw e
    return env.push { enum := if let .ctor t #[] ⟨#[]⟩ 0 := v then some t else none }
  | .ctor tag xs scalars =>
    if let .out n := rep then
      let (args, env, drops) ← operands env (xs.map (·, .own))
      line s!"let mut k{k} = {tag}u32; let mut l{k} = {xs.size}u32; let mut i{k} = m.id();"
      for i in [0:n] do line s!"let mut {part_ k i} = {args[i]?.getD "Val::ERASED"};"
      dropAll env drops
      return env.push { rep }
    simple xs .own .val fun a =>
    if a.size ≤ 8 then s!"m.ctor{a.size}({tag}, {scalars}, [{list a}])" else s!"m.ctor_many({tag}, {scalars}, vec![{list a}])"
  | .proj i x => simple #[x] .ref .val fun a =>
    if (viewed x) then s!"m.ok(B::field_in(&h{x.i}, {a[0]!}, {i})).val()" else s!"m.ok(B::field({a[0]!}, {i}))"
  | .getScalar t w o x =>
    simple #[x] .ref (.num t) fun a =>
    if (viewed x) then s!"m.ok(B::scalar_in(&h{x.i}, {a[0]!}, {w}, {o}, {t.bytes}))"
    else s!"m.ok(B::scalar({a[0]!}, {w}, {o}, {t.bytes}))"
  | .getFloat w o x =>
    simple #[x] .ref .val fun a =>
    if (viewed x) then s!"Val::Float(m.ok(B::scalar_in(&h{x.i}, {a[0]!}, {w}, {o}, 8)))"
    else s!"Val::Float(m.ok(B::scalar({a[0]!}, {w}, {o}, 8)))"
  | .prim p xs =>
    if let (.arrGet t, #[x, i]) := (p, xs) then
      if let some root := within env x lasts then
        let (args, env, drops) ← operands env #[(x, .ref), (i, match t with | some t => .uint t | none => .ref)]
        bindTo k s!"m.ok(B::{if t.isSome then "at_num" else "at"}({list args}))"
        dropAll env drops
        return env.push { borrowed := true, root }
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
    dropAll env drops
    return env.push { rep := .ofInt (primRep p) }
  | .arrGetD d xs i =>
    let default := env[d.i]?.bind fun l =>
      if !l.live then none
      else if let some t := l.enum then some s!"B::R(const \{ &Val::Enum({t}) })"
      else if l.borrowed && l.root.isNone then some s!"v{d.i}" else none
    if let (some default, some root) := (default, within env xs lasts) then
      let (args, env, drops) ← operands env #[(xs, .ref), (i, .ref), (d, .ref)]
      bindTo k s!"m.ok(B::at_or({args[0]!}, {args[1]!}, {default}))"
      dropAll env drops
      return env.push { borrowed := true, root }
    simple #[xs, i, d] .ref .val fun a => s!"m.ok(B::get_or({list a}))"
  | .unbox t x => simple #[x] (.uint t) (.num t) (·[0]!)
  | .fap f xs =>
    let some sig := ctx.sigs[f]? | throw "unknown function"
    unless sig.params.size = xs.size do throw "wrong number of arguments"
    let root := if sig.ret == .ref then comesFrom env sig xs else none
    let (args, env, drops) ← operands env (xs.zip (sig.params.map .ofParam))
    if let some root := root then
      if lasts root then
        bindTo k (call ctx f args)
        dropAll env drops
        return env.push { borrowed := true, root }
    result env drops (call ctx f args) sig.ret
  | .pap f xs =>
    let i ← match (← get).closures.findIdx? (· == f) with
      | some i => pure i
      | none => modifyGet fun st => (st.closures.size, { st with closures := st.closures.push f })
    simple xs .own .val fun a => s!"m.pap(F[{i}].at(), [{list a}])"
  | .ap x ys =>
    let (args, env, drops) ← operands env ((ys.push x).map (·, .own))
    result env drops (apply rep args) rep
  | .const f => forever s!"m.constant(&{ctx.path f "K"}, {ctx.path f})"
  | .setConst f x => simple #[x] .own .val fun a => s!"m.set_constant(&{ctx.path f "K"}, {a[0]!})"
  | .sys op xs =>
    if let some f := sysFn op then
      let (args, env, drops) ← operands env (xs.mapIdx fun i x => (x, if i = 0 then .ref else .own))
      bindTo k s!"m.{f}({list args})"
      dropAll env drops
      return env.push { rep := .ofInt (sysRep op) }
    simple xs .own .val (fun a => s!"m.sys({constant op}, [{list a}])") >>= fun env => do
      let some t := sysRep op | return env
      line s!"let mut v{k} = m.ok(v{k}.uint({tyName t}));"
      return env.set! k { rep := .num t }
  | .force x => simple #[x] .own .val fun a => s!"m.force({a[0]!})"
  | .thread => bindTo k "m.thread()"; return env.push { rep := .num .u64 }
  | .wait x => simple #[x] .own .val fun a => s!"m.wait({a[0]!})"
  | .spawn _ | .newPromise | .resolve .. | .await _ | .memo _ => throw "machine tasks in compiled code"
where
  /-- Bind what a call gives. -/
  result (env : Env) (drops : Array Nat) (call : String) (src : Rep) : Gen Env := do
    line s!"let {pattern env.size rep} = {← convert call src rep};"
    dropAll env drops
    return env.push { rep }

/-- How to hold the parameters of all join points, in the order in which `body` gets to them: the
same way as what all jumps there give, and if one of those is an `Out`, as that. `env` and `joins`
are for the bindings and join points in scope, the latter by position in the result. -/
partial def joinReps (sigs : Array Sig) (ret : Rep) (env : Array Rep) (joins : List Nat)
    (uses : List Uses) (b : Body) : StateM (Array (Array (Option Rep))) Unit := do
  match b with
  | .bind e b => joinReps sigs ret (env.push (bindRep sigs ret uses e b env.size)) joins uses b
  | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => joinReps sigs ret env joins uses b
  | .join n jp b =>
    let us := joinUses ret n jp env.size uses
    let i ← modifyGet fun s => (s.size, s.push (.replicate n none))
    joinReps sigs ret env (i :: joins) (us :: uses) b
    modify fun s => s.modify i fun reps => reps.mapIdx fun k r =>
      match r with
      | some (.out _) => some (.out (max 1 (((us[k]?.bind (·.get)).map (·.fields)).getD 0)))
      | r => r
    joinReps sigs ret (env ++ (← get)[i]!.map (·.getD .val)) joins uses jp
  | .jmp j ys =>
    let some i := joins[j]? | return
    modify fun s => s.modify i fun reps => reps.mapIdx fun k r =>
      let new := (ys[k]?.bind (env[·.i]?)).getD .val
      match r, new with
      | none, _ => some new
      | some (.out n), _ | _, .out n => some (.out n)
      | some old, _ => some (if old == new then old else .val)
  | .case _ alts d => do
    let mut seen : List Nat := []
    for (tag, b) in alts do
      unless seen.contains tag do joinReps sigs ret env joins uses b
      seen := tag :: seen
    if let some b := d then joinReps sigs ret env joins uses b
  | .ret _ | .unreachable | .missing _ => return

/-- How many times the code reads fields or scalars of binding `x`, on the path that reads them
most, up to 2. -/
partial def reads (x : Nat) : Body → Nat
  | .bind e b =>
    let here := match e with
      | .proj _ v | .getScalar _ _ _ v | .getFloat _ _ v => if v.i == x then 1 else 0
      | _ => 0
    min 2 (here + reads x b)
  | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => reads x b
  | .join _ j b => min 2 (reads x j + reads x b)
  | .case _ alts d => alts.foldl (fun n a => max n (reads x a.2)) ((d.map (reads x)).getD 0)
  | _ => 0

/-- Read the constructor of borrowed binding `x` once, if `b` reads its fields or scalars at least
`more` times: for an object of a file, each read would read and check it again. -/
def viewing (env : Env) (x : Nat) (b : Body) (more : Nat) : Gen Env := do
  match env[x]? with
  | some l =>
    if l.live && l.borrowed && l.rep == .val && !l.view && reads x b ≥ more then
      line s!"let h{x} = v{x}.header();"
      return env.set! x { l with view := true }
    else return env
  | none => return env

partial def body (env : Env) (joins : List Join) : Body → Gen Unit
  | .ret x => do
    let ctx ← read
    let mode := ctx.sigs[ctx.self]!.ret.mode
    if mode == .ref && !(env[x.i]?.any fun l => l.live && l.borrowed && l.root.isNone) then
      throw "returning a reference to a value that does not stay"
    let (a, env', _) ← operands env #[({ x with move := true }, mode)]
    let t ← fresh
    line s!"let t{t} = {a[0]!};"
    dropAll env' (ownedIn env')
    line s!"return t{t};"
  | .bind e b => do
    let ctx ← read
    let env ← match e with
      | .proj _ x | .getScalar _ _ _ x | .getFloat _ _ x => viewing env x.i b 1
      | _ => pure env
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
        let ts ← args.mapM fun a => do
          let t ← fresh
          unless a = "" do line s!"let t{t} = {a};"
          pure t
        for t in ts, (rep, _) in sig.params, i in [0:ts.size] do
          if rep != .unit then line s!"v{i} = t{t};"
        modify fun st => { st with loops := true }
        line "continue 'top;"
      else tailCall env modes sig.ret fun a => call ctx f a
    | true, .ap x ys =>
      let rep := match ctx.sigs[ctx.self]!.ret with | .out n => .out n | _ => .val
      tailCall env ((ys.push x).map (·, .own)) rep fun a => apply rep a
    | true, .force x => tailCall env #[(x, .own)] .val fun a => s!"m.force({a[0]!})"
    | _, .proj i x => do
      let some l := env[x.i]? | throw "unbound variable"
      let root := if l.borrowed then l.root else some x.i
      let k := env.size
      if l.opened then
        line s!"let mut v{k} = o{k};"
        return ← body (env.push {}) joins b
      if false && l.live && l.rep == .val && l.owned && !l.borrowed && !l.view && !x.move &&
          !env.any (fun l => l.live && l.root == some x.i) && refilled x.i i (k + 1) [] b then
        line s!"let mut v{k} = m.take_field(&mut v{x.i}, {i});"
        return ← body (env.push {}) joins b
      let parts := if l.owned && !env.any (fun l => l.live && l.root == some x.i) then
        ((opens x.i (.bind e b) k).filter fun ps => ps.any (!·.2.2)).getD #[] else #[]
      let fields := parts.map (·.2.1)
      if !parts.isEmpty && (List.range fields.size).all (fun i => !(fields.extract 0 i).contains fields[i]!) then
        let outs := list (parts.map (s!"mut o{·.1}"))
        if let .out n := l.rep then
          for (d, f, _) in parts do line s!"let mut o{d} = {part_ x.i f};"
          for f in [0:n] do unless fields.contains f do line s!"m.done({part_ x.i f});"
        else if fields.size ≤ 8 then line s!"let [{outs}] = m.open{fields.size}(v{x.i}, [{list (fields.map toString)}]);"
        else
          line s!"let mut o = [const \{ Val::ERASED }; {fields.size}];"
          line s!"m.open_some(v{x.i}, &[{list (fields.map toString)}], &mut o);"
          line s!"let [{outs}] = o;"
        line s!"let mut v{k} = o{k};"
        return ← body ((env.set! x.i { l with live := false, opened := true }).push {}) joins b
      if l.live && !x.move && l.rep matches .out _ && borrows root k b (k + 1) then
        line s!"let mut v{k} = B::R(&{part_ x.i i});"
        body (env.push { borrowed := true, root }) joins b
      else if let (true, .out _) := (l.live, l.rep) then
        line s!"let mut v{k} = {part_ x.i i}.clone();"
        if x.move then dropAll env #[x.i]
        body ((if x.move then env.set! x.i { l with live := false } else env).push {}) joins b
      else if l.live && l.rep == .val && (l.borrowed || !x.move) && borrows root k b (k + 1) then
        if l.view then line s!"let mut v{k} = m.ok(B::field_in(&h{x.i}, v{x.i}, {i}));"
        else line s!"let mut v{k} = m.ok({if l.borrowed then s!"v{x.i}" else s!"B::R(&v{x.i})"}.field_ref({i}));"
        let env := if x.move then env.set! x.i { l with live := false } else env
        body (env.push { borrowed := true, root }) joins b
      else body (← expr env e .val fun _ => false) joins b
    | _, _ => do
      let rep := bindRep ctx.sigs ctx.sigs[ctx.self]!.ret (joins.map (·.uses)) e b env.size
      -- A new constructor gets the scalars that are written right after, without being written to.
      if let (.val, .ctor tag xs scalars) := (rep, e) then
        let (writes, rest) := scalarWrites env xs.size env.size b
        if !writes.isEmpty && xs.size ≤ 8 then
          let (args, env', drops) ← operands env (xs.map (·, .own))
          let (ns, _, _) ← operands env (writes.map fun (_, _, y, t) => (y, Mode.uint t))
          let t ← fresh
          let ws := writes.zip ns |>.map fun ((at_, width, _), v) => s!"({at_}, {width}, {v})"
          line s!"let t{t} = m.ok(Scalars::with({scalars}, [{list ws}]));"
          bindTo env.size s!"m.ctor{xs.size}s({tag}, t{t}, [{list args}])"
          dropAll env' drops
          return ← body (env'.push {}) joins rest
      body (← expr env e rep fun root => borrows root env.size b (env.size + 1)) joins b
  | .drop x b => do
    let some l := env[x]? | throw "unbound variable"
    if l.owned then dropAll env #[x]
    body (env.set! x { l with live := false }) joins b
  | .setField x i y b => do
    let ((y, env), x) := (← value env x y, x)
    line s!"m.ok(v{x}.set_field({i}, {y})); m.renew(&mut v{x});"
    body env joins b
  | .setScalar x w o n y b => do
    let ((y, env), x) := (← value env x y, x)
    line s!"m.ok(v{x}.set_scalar({w}, {o}, {n}, &{y})); m.renew(&mut v{x});"
    body env joins b
  | .setTag x t b => do
    unless (env[x]?.map (·.owned)).getD false do throw "updating a borrowed value"
    line s!"m.ok(v{x}.set_tag({t})); m.renew(&mut v{x});"
    body env joins b
  | .join n jp b => do
    let label ← fresh
    let depth := env.size
    let used := (usedBy (depth + n) (joins.map (·.used)) jp).below depth
    let uses := joinUses (← read).sigs[(← read).self]!.ret n jp depth (joins.map (·.uses))
    let reps ← modifyGet fun st => (st.joins.headD #[], { st with joins := st.joins.tail })
    unless reps.size = n do throw "a join point without types"
    let names := reps.mapIdx fun i r => pattern (depth + i) r
    line s!"let {tuple names}: {tuple (reps.map Rep.rust)} = 'j{label}: \{"
    body env ({ depth, reps, used, uses, label } :: joins) b
    line "};"
    -- The jumps forget what is not used here.
    let env := env.mapIdx fun i l => if used.has i then l else { l with live := false }
    body (env ++ reps.map fun r => if r == .ref then { borrowed := true } else { rep := r }) joins jp
  | .jmp j ys => do
    let some j := joins[j]? | throw "unknown join point"
    unless ys.size = j.reps.size do throw "wrong number of arguments"
    let (args, env, drops) ← operands env (ys.zip (j.reps.map Rep.mode))
    let t ← fresh
    line s!"let t{t} = {tuple (args.map fun a => if a = "" then "()" else a)};"
    dropAll env drops
    dropAll env ((ownedIn env j.used).filter (· < j.depth))
    line s!"break 'j{j.label} t{t};"
  | .case x alts d => do
    let some l := env[x]? | throw "unbound variable"
    let env ← viewing env x (.case x alts d) 1
    let some l := env[x]? | throw "unbound variable"
    let scrutinee := match l.live, l.rep with
      | true, .num _ => s!"v{x}"
      | true, .out _ => s!"k{x}"
      | true, .val => if l.view then s!"m.ok(B::branch_in(&h{x}, v{x}))" else s!"m.ok(v{x}.branch())"
      | _, _ => "m.ok(Val::ERASED.branch())"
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

/-- In functions with more copies than this, each is a call instead of code in place. There are about a
hundred, mostly macros. One with 4000 copies took the Rust compiler more than 20 minutes, because
each copy has a branch, and a pass of LLVM takes much longer the more of them a function has. -/
def manyCopies : Nat := 200

/-- A function, and the one that closures call instead, which takes its arguments from a list. -/
def function (ctx : Ctx) (name : Name) (f : Fn) (st : State) : String × State := Id.run do
  let sig := ctx.sigs[ctx.self]!
  let params := sig.params.mapIdx fun i (rep, borrowed) =>
    let held := if !borrowed then Rep.rust rep else if sig.from_.testBit i then "B<'r>" else "B<'a>"
    if rep == .unit then "" else s!", mut v{i}: {held}"
  -- What the result comes from has to stay for longer than the rest.
  let lifetime := if sig.from_ ≠ 0 then "<'r: 'a, 'a>" else if sig.params.any (·.2) then "<'a>" else ""
  let ret := if sig.ret != .ref then Rep.rust sig.ret else if sig.from_ ≠ 0 then "B<'r>" else "B<'static>"
  let place := if f.arity = 0 then s!"pub static K{ctx.id ctx.self}: OnceLock<Val> = OnceLock::new();\n" else ""
  let head := s!"{place}/// {name}\npub fn f{ctx.id ctx.self}{lifetime}(m: &mut Rt{String.join params.toList}) -> {ret} \{\n"
  let env : Env := sig.params.map fun (rep, borrowed) => { rep, borrowed }
  let code := ((prune (.replicate f.arity none) [] f.body).run #[]).1
  let joins := ((joinReps ctx.sigs sig.ret (sig.params.map (·.1)) [] [] code).run #[]).2
  let lasting := (sig.origins ctx.sigs code).1
  let joins := joins.toList.mapIdx fun i reps => reps.mapIdx fun k r =>
    let r := r.getD .val
    if r == .val && ((lasting[i]?.bind (·[k]?)).bind id).isSome then .ref else r
  let (r, st) := ((body env [] code).run ctx).run { st with out := "", next := 0, loops := false, joins } |>.run
  let code := match r with
    | .ok () =>
      let out := if (st.out.splitOn ".clone()").length > manyCopies then st.out.replace ".clone()" ".dup()" else st.out
      if st.loops then "'top: loop {\n" ++ out ++ "}\n" else out
    | .error e => s!"m.missing({quote s!"{name}: {e}"})\n"
  let args := sig.params.mapIdx fun i (rep, borrowed) =>
    match rep with
    | .num _ => s!", a{i}"
    | .unit => ""
    | _ => if borrowed then s!", B::R(&*a{i})" else s!", take(a{i})"
  let numbers := sig.params.mapIdx fun i (rep, _) =>
    match rep with
    | .num t => s!"let a{i} = \{ let n = m.ok(a{i}.uint({tyName t})); m.done(take(a{i})); n };\n"
    | .unit => s!"m.done(take(a{i}));\n"
    | _ => ""
  let frees := sig.params.mapIdx fun i (_, borrowed) => if borrowed then s!"m.done(take(a{i}));\n" else ""
  let call := s!"f{ctx.id ctx.self}(m{String.join args.toList})"
  let result := match sig.ret with
    | .num t => s!"Val::num({tyName t}, {call})"
    | .out _ => s!"\{ let r = {call}; m.hold(r) }"
    | .ref => s!"{call}.val()"
    | _ => call
  let slots := list ((Array.range sig.params.size).map (s!"a{·}"))
  -- Cold, so that Rust does not copy the function into it: it is only how calls by name and of
  -- closures reach the function.
  let entry := s!"#[cold]\npub fn e{ctx.id ctx.self}(m: &mut Rt, a: &mut [Val]) -> Val \{
let [{slots}] = a else \{ m.stop(Trap::arityMismatch) };
{String.join numbers.toList}let r = {result};
{String.join frees.toList}r
}\n"
  return (head ++ code ++ "}\n" ++ (if ctx.closed then entry else ""), st)

/-- Where a value comes from: `old` if it may be an object that exists already, and otherwise it is
new or what one of the functions in `calls` returns. -/
structure Source where
  old : Bool := false
  calls : Array FnId := #[]
  deriving Inhabited

def Source.or (a b : Source) : Source := { old := a.old || b.old, calls := a.calls ++ b.calls }

/-- Where the results of a function come from. The state has this for the parameters of all join
points so far, and the results. -/
partial def sources (env : Array Source) (joins : List Nat) (b : Body) :
    StateM (Array (Array Source) × Source) Unit := do
  match b with
  | .bind e b =>
    let source : Source := match e with
      | .ctor _ _ 0 | .lit (.ctor _ #[] _ _) => {}
      | .fap f _ => { calls := #[f] }
      | _ => { old := true }
    sources (env.push source) joins b
  | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => sources env joins b
  | .join n jp b =>
    let i ← modifyGet fun (s, r) => (s.size, s.push (.replicate n {}), r)
    sources env (i :: joins) b
    sources (env ++ (← get).1[i]!) joins jp
  | .jmp j ys =>
    let some i := joins[j]? | return
    modify fun (s, r) => (s.modify i (·.mapIdx fun k old => old.or ((ys[k]?.bind (env[·.i]?)).getD {})), r)
  | .case _ alts d => do
    for (_, b) in alts do sources env joins b
    if let some b := d then sources env joins b
  | .ret x => modify fun (s, r) => (s, r.or (env[x.i]?.getD { old := true }))
  | .unreachable | .missing _ => return

/-- Which functions return an `Out`, given what Lean's types say about their results. For most types
only those that always make a new constructor: there is no use in taking one apart that is there. -/
def outs (prog : Program) (names : Array Name) (small : Name → Option Types.Small) : Array (Option Nat) := Id.run do
  let given := prog.mapIdx fun i _ => names[i]?.bind small
  let from_ := prog.mapIdx fun i f =>
    match given[i]! with
    | some { always := false, .. } => ((sources (.replicate f.arity { old := true }) [] f.body).run (#[], {})).2.2
    | _ => {}
  let mut out := given.mapIdx fun i s => if from_[i]!.old then none else s.map (·.fields)
  repeat
    let next := out.mapIdx fun i n => if from_[i]!.calls.all fun f => (out[f]?.getD none).isSome then n else none
    if next == out then break
    out := next
  return out

partial def callees (b : Body) (acc : Array FnId) : Array FnId :=
  match b with
  | .bind e b => callees b (if let .fap f _ := e then acc.push f else acc)
  | .drop _ b | .setTag _ _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b => callees b acc
  | .join _ j b => callees b (callees j acc)
  | .case _ alts d =>
    let acc := alts.foldl (fun s a => callees a.2 s) acc
    match d with | some b => callees b acc | none => acc
  | _ => acc

/-- Let functions return a reference if all that they return outlives the call. This starts with all
functions that return a `Val`, and looks again at those that call one for which that was wrong. -/
def withRefs (prog : Program) (sigs : Array Sig) : Array Sig := Id.run do
  let mut sigs := sigs.mapIdx fun i s => if s.ret == .val && prog[i]!.arity > 0 then { s with ret := .ref } else s
  let mut callers : Array (Array FnId) := .replicate prog.size #[]
  for f in prog, i in [0:prog.size] do
    if sigs[i]!.ret == .ref then
      for c in callees f.body #[] do
        if c < callers.size then callers := callers.modify c (·.push i)
  let mut todo := (Array.range prog.size).filter fun i => sigs[i]!.ret == .ref
  while !todo.isEmpty do
    let mut next : Std.TreeSet Nat := {}
    for i in todo do
      let sig := sigs[i]!
      if sig.ret != .ref then continue
      let code := ((prune (.replicate prog[i]!.arity none) [] prog[i]!.body).run #[]).1
      let new := match (sig.origins sigs code).2 with
        | some from_ => { sig with from_ }
        | none => { sig with ret := .val, from_ := 0 }
      if new.ret != sig.ret || new.from_ != sig.from_ then
        sigs := sigs.set! i new
        next := callers[i]!.foldl (·.insert ·) next
    todo := next.toArray
  return sigs

def signatures (prog : Program) (names : Array Name) (decl? : Name → Option Lean.IR.Decl)
    (small : Name → Option Types.Small) : Array Sig :=
  let outs := outs prog names small
  withRefs prog <| prog.mapIdx fun i f =>
    let plain : Sig := { params := .replicate f.arity (.val, false) }
    -- Functions that were added to the program have no types.
    match (names[i]?.bind decl?).map Sig.ofDecl with
    | some s =>
      if s.params.size ≠ f.arity then plain
      else if let (.val, some n) := (s.ret, outs[i]?.getD none) then { s with ret := .out n }
      else s
    | none => plain

def header : String := "// Written by LeanMachine/ToRust.lean.
#![forbid(unsafe_code)]
#![allow(unused, unreachable_code, non_snake_case)]
use lean_machine_runtime::rt::*;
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

/-- The given functions, and the tables that the runtime needs for them. -/
def part (prog : Program) (names : Array Name) (ids : Array Nat) (sigs : Array Sig)
    (closures : Std.HashSet FnId) (home : Array Nat) (fs : Array FnId) : String := Id.run do
  let mut out := ""
  let mut st : State := {}
  for i in fs do
    let ctx := { self := i, sigs, home, ids, closed := closures.contains i }
    let (code, st') := function ctx (names[i]?.getD `unknown) prog[i]! st
    out := out ++ code
    st := st'
  for (p, n) in st.prims, i in [0:st.prims.size] do out := out ++ primFn i p n
  let id (f : FnId) : Nat := ids[f]?.getD 0
  out := out ++ s!"static L: [OnceLock<Val>; {st.lits.size}] = [const \{ OnceLock::new() }; {st.lits.size}];\n" ++
    s!"static F: [Fun; {st.closures.size}] = [{list (st.closures.map (s!"Fun::new({id ·})"))}];\n" ++
    "pub static PART: Part = Part {\nvalues: &L,\nuses: &F,\nfns: &[\n"
  for i in fs do
    if closures.contains i then out := out ++ s!"({id i}, {prog[i]!.arity}, e{id i}),\n"
  out := out ++ "],\nlits: &[\n"
  for l in st.lits do out := out ++ l ++ ",\n"
  return out ++ "],\n};\n"

/-- `table` is the program's table of functions by name (`LeanMachine/Functions.lean`). -/
def mainFn (parts : Array String) (start : String) (table : String := "&[]") : String :=
  s!"static PARTS: [&Part; {parts.size}] = [{list (parts.map ("&" ++ ·))}];\nfn main() \{\nmain_(&PARTS, {start}, {table})\n}\n"

/-- A whole program. It applies function `start` to its input. -/
def program (prog : Program) (names : Array Name) (decl? : Name → Option Lean.IR.Decl)
    (small : Name → Option Types.Small) (start : FnId) : String :=
  let closures := prog.foldl (fun s f => closed f.body s) {start}
  let ids := numbers names
  let code := part prog names ids (signatures prog names decl? small) closures #[] (Array.range prog.size)
  header ++ code ++ mainFn #["PART"] s!"e{ids[start]?.getD 0}"

/-! ## Programs too large for one crate

Crates cannot refer to each other in circles. So functions that call each other are kept together,
and every crate only refers to crates of lower levels. -/

/-- The functions that `b` calls directly, and the size of `b`. Closures refer to functions by
number, so they don't count. -/
partial def calls (b : Body) (acc : Array FnId × Nat) : Array FnId × Nat :=
  let acc := (acc.1, acc.2 + 1)
  match b with
  | .bind e b => calls b <| match e with
    | .fap f _ | .const f | .setConst f _ => (acc.1.push f, acc.2)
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

/-- What an earlier plan says: for each crate its level, and the numbers of its functions. -/
abbrev Earlier := Array (Nat × Array Nat)

/-- The text of a plan, for the next time. -/
def Plan.text (p : Plan) (ids : Array Nat) : String := Id.run do
  let mut out := ""
  for fs in p.crates, l in p.level do
    out := out ++ " ".intercalate (toString l :: (fs.map fun f => toString ids[f]!).toList) ++ "\n"
  return out

def Earlier.parse (text : String) : Option Earlier := do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    match ← (line.splitOn " ").mapM (·.toNat?) with
    | l :: fs => out := out.push (l, fs.toArray)
    | [] => none
  return out

/-- Crates of at most about `limit` instructions. Each has a level, and refers only to crates of
lower levels, so that those of one level can be compiled at the same time. `module` is the position
of the module that a function comes from: crates should have what belongs together.

Functions stay in the crate that they have in the `earlier` plan, if that is still possible. So after
a small change most crates are the same, and Cargo doesn't compile them again. -/
def plan (prog : Program) (module : FnId → Nat) (limit : Nat) (ids : Array Nat := #[]) (earlier : Earlier := #[]) :
    Plan := Id.run do
  let found := prog.map fun f => calls f.body (#[], 0)
  let edges := found.map (·.1)
  let gs := groups edges
  let size (g : Array FnId) : Nat := g.foldl (fun s f => s + found[f]!.2 + 5) 0
  let mut crates : Array (Array FnId) := #[]
  let mut sizes : Array Nat := #[]
  let mut level : Array Nat := #[]
  let mut home : Array Nat := .replicate prog.size 0
  -- The crates of each level that have room, with the module of the last function in each.
  let mut room : Array (Array (Nat × Nat)) := #[]
  -- Where the earlier plan has each function: the crate and the position in it.
  let mut at_ : Std.HashMap Nat (Nat × Nat) := {}
  for (_, fs) in earlier, k in [0:earlier.size] do
    for f in fs, i in [0:fs.size] do at_ := at_.insert f (k, i)
  let before (f : FnId) : Option (Nat × Nat) := ids[f]?.bind (at_[·]?)
  if !earlier.isEmpty then
    crates := .replicate earlier.size #[]
    sizes := .replicate earlier.size 0
    level := earlier.map (·.1)
    let mut last : Array Nat := .replicate earlier.size 0
    for f in [0:prog.size] do
      if let some (k, _) := before f then
        sizes := sizes.modify k (· + found[f]!.2 + 5)
        last := last.modify k (max · (module f))
    for k in [0:earlier.size] do
      while room.size ≤ level[k]! do room := room.push #[]
      room := room.modify level[k]! (·.push (k, last[k]!))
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
    let old : Option Nat := (before g[0]!).map Prod.fst
    let stays := match old with
      | some c => (below.isEmpty || top < level[c]! || (top = level[c]! && below == #[c])) &&
          g.all fun f => (before f).map Prod.fst == old
      | none => false
    -- Their size counts already where they were.
    for f in g do
      if let some (c, _) := before f then sizes := sizes.modify c (· - (found[f]!.2 + 5))
    if stays then k := old.getD 0
    else if below.size = 1 && sizes[below[0]!]! + n ≤ limit then k := below[0]!
    else
      let l := if below.isEmpty then 0 else top + 1
      while room.size ≤ l do room := room.push #[]
      -- Prefer a crate with functions of a module nearby.
      let distance (x : Nat × Nat) : Nat := if x.2 ≤ m then m - x.2 else x.2 - m
      let open_ : Array (Nat × Nat) := room[l]!.filter fun (x : Nat × Nat) => sizes[x.1]! + n ≤ limit
      let best := open_.foldl (init := none) fun (b : Option (Nat × Nat)) x =>
        match b with | some y => if distance x < distance y then some x else b | none => some x
      let best := if open_.size < 4 then best.filter (distance · < 20) else best
      match best with
      | some (c, _) =>
        k := c
        room := room.set! l (open_.map fun (x : Nat × Nat) => if x.1 = c then (c, m) else x)
      | none =>
        crates := crates.push #[]; sizes := sizes.push 0; level := level.push l
        room := room.set! l (open_.push (k, m))
    crates := crates.modify k (· ++ g)
    sizes := sizes.modify k (· + n)
    for f in g do home := home.set! f k
  -- What was there before comes first, in the same order.
  if !earlier.isEmpty then
    crates := crates.mapIdx fun k fs =>
      let (old, new) := fs.partition fun f => (before f).any (·.1 == k)
      let pos (f : FnId) : Nat := ((before f).map (·.2)).getD 0
      old.qsort (pos · < pos ·) ++ new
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

/-- `target` as a path relative to `base`. Both are absolute, without links. -/
def relative (base target : System.FilePath) : System.FilePath :=
  let (a, b) := (base.components, target.components)
  let common := ((a.zip b).takeWhile fun (x, y) => x == y).length
  System.mkFilePath (List.replicate (a.length - common) ".." ++ b.drop common)

/-- Writes a program as a Cargo package, with one more package for each crate of the plan. Returns how
many of those are not as they were. `runtime` is the path of the runtime's package, without links: the
manifests name it relative to `dir`, so that the two can be moved together. Closures of the functions in `table` are part of the input. -/
def writeCrates (dir : System.FilePath) (runtime : String) (prog : Program) (names : Array Name)
    (decl? : Name → Option Lean.IR.Decl) (small : Name → Option Types.Small) (start : FnId) (table : Array FnId)
    (p : Plan) (ids : Array Nat) : IO Nat := do
  let sigs := signatures prog names decl? small
  let closures := prog.foldl (fun s f => closed f.body s) (.ofArray (table.push start))
  IO.FS.createDirAll dir
  let runtime := relative (← IO.FS.realPath dir) runtime
  let manifest (name : String) (uses : Array Nat) (up : String) : String :=
    s!"[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\n" ++
    s!"lean-machine-runtime = \{ path = \"{up}{runtime}\", features = [\"threads\"] }\n" ++
    String.join (uses.toList.map fun k => s!"c{k} = \{ path = \"{up}c{k}\" }\n")
  IO.eprintln s!"{(sigs.filter (·.ret matches .out _)).size} functions return constructors as Rust values, {(sigs.filter (·.ret == .ref)).size} references"
  let changed ← IO.mkRef 0
  for fs in p.crates, k in [0:p.crates.size] do
    let at_ := dir / s!"c{k}"
    IO.FS.createDirAll (at_ / "src")
    let a ← write (at_ / "src" / "lib.rs") (header ++ part prog names ids sigs closures p.home fs)
    let b ← write (at_ / "Cargo.toml") (manifest s!"c{k}" p.uses[k]! "../")
    if a || b then changed.modify (· + 1)
  let all := Array.range p.crates.size
  IO.FS.createDirAll (dir / "src")
  -- A workspace of its own: Cargo would otherwise build the runtime once for all the packages of a
  -- workspace, with the features of all, and the interpreter in it cannot have `threads`.
  let _ ← write (dir / "Cargo.toml") <| manifest "lean-machine-compiler" all "" ++
    "[workspace]\n[profile.release]\npanic = \"abort\"\n" ++
    -- After a change, the crates that depend on it are built again: this keeps what they compiled.
    -- A full build also takes less time, and the program is as fast.
    "incremental = true\n"
  -- Otherwise the code gets the address of everything in other crates from a table in memory.
  IO.FS.createDirAll (dir / ".cargo")
  let _ ← write (dir / ".cargo" / "config.toml") "[build]\nrustflags = [\"-C\", \"relocation-model=static\"]\n"
  let _ ← write (dir / "src" / "main.rs") <| header ++
    mainFn (all.map fun k => s!"c{k}::PART") s!"c{p.home[start]!}::e{ids[start]!}"
      -- Written next to it, by `lean-machine-dev`: see `Main.lean`.
      "include_bytes!(\"../functions.bin\")"
  let _ ← write (dir / "plan.txt") (p.text ids)
  changed.get
where
  /-- Cargo compiles again what has been written, so leave a file that is right already. Says whether
  it was not. -/
  write (path : System.FilePath) (text : String) : IO Bool := do
    if ← path.pathExists then
      if (← IO.FS.readFile path) == text then return false
    IO.FS.writeFile path text
    return true

end LeanMachine.ToRust
