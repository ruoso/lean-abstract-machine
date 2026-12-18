import LeanMachine.Concurrent

/-!
# The core instruction set

A small pure language with closures, constructors and task-owned references
(spec sections 2, 3 and 5), given as a task language for the concurrent layer.

Every operand is checked: anything that does not fit is a `CoreTrap`, never an
assumption.
-/

namespace LeanMachine.Core

abbrev FnId := Nat

/-- A variable is a de Bruijn index: `0` is the most recent binding. -/
abbrev Var := Nat

/-- The fixed-width unsigned integer types. `usize` is taken to have 64 bits. -/
inductive IntTy where
  | u8 | u16 | u32 | u64 | usize
  deriving Repr, DecidableEq

def IntTy.bits : IntTy → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 | .usize => 64

/-- Plain data: a value that names no reference, promise or task. Used as memo keys. -/
inductive Data where
  | nat (n : Nat)
  | uint (ty : IntTy) (n : Nat)
  | ctor (tag : Nat) (fields : List Data)
  | clo (fn : FnId) (args : List Data)
  | erased
  | str (s : String)
  | array (xs : List Data)
  deriving Repr

-- Lean cannot derive this for a type nested in `List`.
mutual
def Data.decEq : (a b : Data) → Decidable (a = b)
  | .nat a, .nat b => decidable_of_iff (a = b) (by simp)
  | .uint a m, .uint b n => decidable_of_iff (a = b ∧ m = n) (by simp)
  | .ctor a as, .ctor b bs =>
    have := Data.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | .clo a as, .clo b bs =>
    have := Data.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | .erased, .erased => isTrue rfl
  | .str a, .str b => decidable_of_iff (a = b) (by simp)
  | .array as, .array bs =>
    have := Data.decEqList as bs
    decidable_of_iff (as = bs) (by simp)
  | .nat _, .uint .. | .nat _, .ctor .. | .nat _, .clo .. | .nat _, .erased
  | .nat _, .str _ | .nat _, .array _ | .uint .., .nat _ | .uint .., .ctor ..
  | .uint .., .clo .. | .uint .., .erased | .uint .., .str _ | .uint .., .array _
  | .ctor .., .nat _ | .ctor .., .uint .. | .ctor .., .clo .. | .ctor .., .erased
  | .ctor .., .str _ | .ctor .., .array _ | .clo .., .nat _ | .clo .., .uint ..
  | .clo .., .ctor .. | .clo .., .erased | .clo .., .str _ | .clo .., .array _
  | .erased, .nat _ | .erased, .uint .. | .erased, .ctor .. | .erased, .clo ..
  | .erased, .str _ | .erased, .array _ | .str _, .nat _ | .str _, .uint ..
  | .str _, .ctor .. | .str _, .clo .. | .str _, .erased | .str _, .array _
  | .array _, .nat _ | .array _, .uint .. | .array _, .ctor .. | .array _, .clo ..
  | .array _, .erased | .array _, .str _ => isFalse (by simp)

def Data.decEqList : (as bs : List Data) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    have := Data.decEq a b
    have := Data.decEqList as bs
    decidable_of_iff (a = b ∧ as = bs) (by simp)
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
end

instance : DecidableEq Data := Data.decEq

abbrev TaskId := LeanMachine.TaskId Data
abbrev PromiseId := LeanMachine.PromiseId Data

inductive Val where
  | nat (n : Nat)
  | uint (ty : IntTy) (n : Nat)
  | ctor (tag : Nat) (fields : List Val)
  /-- A function applied to fewer arguments than it takes. -/
  | clo (fn : FnId) (args : List Val)
  /-- The `i`-th reference created by task `owner`. -/
  | ref (owner : TaskId) (i : Nat)
  | promise (p : PromiseId)
  | task (t : TaskId)
  /-- A type or proof removed by the compiler. -/
  | erased
  | str (s : String)
  | array (xs : Array Val)
  deriving Repr, BEq, Inhabited

def Val.unit : Val := .ctor 0 []

/-- The value as plain data, if it is. -/
def Val.toData? : Val → Option Data
  | .nat n => some (.nat n)
  | .uint ty n => some (.uint ty n)
  | .ctor tag fs => (fs.mapM Val.toData?).map (.ctor tag)
  | .clo fn args => (args.mapM Val.toData?).map (.clo fn)
  | .erased => some .erased
  | .str s => some (.str s)
  | .array ⟨xs⟩ => (xs.mapM Val.toData?).map .array
  | .ref .. | .promise _ | .task _ => none

def Data.toVal : Data → Val
  | .nat n => .nat n
  | .uint ty n => .uint ty n
  | .ctor tag fs => .ctor tag (fs.map Data.toVal)
  | .clo fn args => .clo fn (args.map Data.toVal)
  | .erased => .erased
  | .str s => .str s
  | .array xs => .array (xs.map Data.toVal).toArray

/-- A comparison result: Lean represents `Bool` as a byte. -/
def Val.bool (b : Bool) : Val := .uint .u8 b.toNat

inductive BinOp where
  | add | sub | mul | div | mod | pow | gcd | land | lor | xor | shl | shr
  deriving Repr, BEq

inductive Cmp where
  | eq | lt | le
  deriving Repr, BEq

/-- Operations on plain values. Each is defined by the Lean function it implements;
`Prim.eval` gives the meanings. -/
inductive Prim where
  | natBin (op : BinOp) | natCmp (op : Cmp) | natLog2 | natPred
  | uintBin (ty : IntTy) (op : BinOp) | uintCmp (ty : IntTy) (op : Cmp)
  | uintNot (ty : IntTy) | uintNeg (ty : IntTy) | uintLog2 (ty : IntTy)
  | uintOfNat (ty : IntTy) | uintToNat (ty : IntTy)
  /-- Convert between widths, dropping the high bits if need be. -/
  | uintCast (src dst : IntTy)
  | boolAnd | boolOr
  /-- The number of bits in `usize`, given the unit value. -/
  | platformBits
  /-- Return the last argument: for operations that only matter to Lean's runtime. -/
  | last (arity : Nat)
  /-- Report a panic: given the default value and the message, continue with the default. -/
  | panic
  | strOfList | strAppend | strPush | strLength | strByteSize | strEq | strLt | strHash
  | strGet | strGet? | strNext | strPrev | strAtEnd | strSet | strExtract | strIsValidPos
  /-- The variants that Lean calls only with a proof that the position is in range. -/
  | strGetFast | strNextFast | strExtractFast | strGetByte (ty : Option IntTy)
  /-- Whether two ranges of bytes are equal. -/
  | strMemEq
  | strOfUSize
  | arrOfList | arrToList | arrEmpty | arrReplicate | arrSize | arrUSize | arrPush | arrPop
  /-- Read with a default for an index out of range. -/
  | arrGetD
  /-- Write and swap, doing nothing if an index is out of range. -/
  | arrSetD | arrSwapD
  /-- The variants that Lean calls only with a proof that the index is in range. -/
  | arrGet (ty : Option IntTy) | arrSet (ty : Option IntTy) | arrSwap
  deriving Repr, BEq

inductive Expr where
  | lit (n : Nat)
  /-- A fixed-width literal, reduced to its width. -/
  | uint (ty : IntTy) (n : Nat)
  | str (s : String)
  | erased
  | ctor (tag : Nat) (xs : List Var)
  | proj (i : Nat) (x : Var)
  /-- A copy of a constructor with field `i` replaced. -/
  | setField (x : Var) (i : Nat) (y : Var)
  /-- A copy of a constructor with another tag. -/
  | setTag (x : Var) (tag : Nat)
  | prim (p : Prim) (xs : List Var)
  /-- Check that a value has the given fixed-width type. -/
  | unbox (ty : IntTy) (x : Var)
  /-- Full application: the argument count must match. -/
  | fap (f : FnId) (xs : List Var)
  /-- Make a closure. -/
  | pap (f : FnId) (xs : List Var)
  /-- Apply a closure. -/
  | ap (x : Var) (ys : List Var)
  | mkRef (x : Var)
  | getRef (r : Var)
  | setRef (r x : Var)
  /-- Start a task that applies a closure to the unit value. -/
  | spawn (x : Var)
  | newPromise
  | resolve (p x : Var)
  /-- Wait for a task or a promise. -/
  | await (x : Var)
  /-- The result of applying a closure to the unit value, computed at most once in
  the whole run. The closure must be plain data: it is the memo key. -/
  | memo (x : Var)
  deriving Repr

inductive Body where
  | ret (x : Var)
  | bind (e : Expr) (b : Body)
  /-- Declare a join point of `arity` parameters, with body `jp`, for use in `b`. -/
  | join (arity : Nat) (jp b : Body)
  /-- Continue at a join point: `0` is the most recent. -/
  | jmp (j : Nat) (ys : List Var)
  /-- Branch on a constructor tag or fixed-width value: the first alternative with that tag, else the default. -/
  | case (x : Var) (alts : List (Nat × Body)) (default : Option Body)
  | unreachable
  /-- Something the machine does not support, by name. -/
  | missing (name : String)
  deriving Repr, Inhabited

structure Fn where
  arity : Nat
  body : Body
  deriving Repr, Inhabited

abbrev Program := List Fn

inductive CoreTrap where
  | unboundVar | unknownFn | arityMismatch
  | notNat | notCtor | notClosure | notRef | notPromise | notAwaitable | notData
  | fieldOutOfRange | noAlternative | unreachable
  /-- A task used a reference created by another task. -/
  | foreignRef
  | danglingRef
  | unknownJoin
  | notUInt
  | primArity
  | notArray
  | notString
  /-- A `u32` that is not a Unicode scalar value. -/
  | notChar
  /-- An index or position out of range, where Lean relies on a proof that it isn't. -/
  | outOfRange
  | missing (name : String)
  deriving Repr, BEq

/-- A join point in scope: the bindings and join points where it was declared. -/
inductive JoinPoint where
  | mk (env : List Val) (arity : Nat) (body : Body) (joins : List JoinPoint)
  deriving Repr, Inhabited

inductive Frame where
  /-- Bind the returned value and continue. -/
  | bind (env : List Val) (joins : List JoinPoint) (b : Body)
  /-- Apply the returned closure to leftover arguments. -/
  | app (args : List Val)
  deriving Repr, Inhabited

inductive Control where
  | run (env : List Val) (joins : List JoinPoint) (b : Body)
  | ret (v : Val)
  | apply (f : Val) (args : List Val)
  deriving Repr, Inhabited

structure Cfg where
  control : Control
  stack : List Frame := []
  /-- The contents of this task's references. Other tasks may hold a `Val.ref` naming
  one of them, but have no way to reach its contents. -/
  refs : List Val := []
  /-- How many children this task has started. -/
  kids : Nat := 0
  /-- How many promises this task has created. -/
  proms : Nat := 0
  deriving Repr, Inhabited

abbrev Act := Action Cfg Val CoreTrap Data

def lookups (env : List Val) (xs : List Var) : Option (List Val) :=
  xs.mapM (env[·]?)

/-- A fixed-width value, wrapping around. -/
def Val.ofNat (ty : IntTy) (n : Nat) : Val := .uint ty (n % 2 ^ ty.bits)

def Val.char (c : Char) : Val := .uint .u32 c.toNat

namespace Val

/-! Each of these reads a value of one kind, and traps on any other. -/

def nat? : Val → Except CoreTrap Nat
  | .nat n => .ok n
  | _ => .error .notNat

def uint? (ty : IntTy) : Val → Except CoreTrap Nat
  | .uint ty' n => if ty' = ty then .ok n else .error .notUInt
  | _ => .error .notUInt

/-- An index, which is a `Nat` unless a fixed-width type is given. -/
def index? : Option IntTy → Val → Except CoreTrap Nat
  | none, v => v.nat?
  | some ty, v => v.uint? ty

def pos? (v : Val) : Except CoreTrap String.Pos.Raw := return ⟨← v.nat?⟩

def char? (v : Val) : Except CoreTrap Char := do
  let n ← v.uint? .u32
  if n.isValidChar then return Char.ofNat n else throw .notChar

def str? : Val → Except CoreTrap String
  | .str s => .ok s
  | _ => .error .notString

def array? : Val → Except CoreTrap (Array Val)
  | .array xs => .ok xs
  | _ => .error .notArray

def ofList : List Val → Val
  | [] => .ctor 0 []
  | v :: vs => .ctor 1 [v, ofList vs]

def list? : Val → Except CoreTrap (List Val)
  | .ctor 0 [] => .ok []
  | .ctor 1 [v, vs] => return v :: (← vs.list?)
  | _ => .error .notCtor

end Val

def BinOp.eval : BinOp → Nat → Nat → Nat
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·) | .div => (· / ·) | .mod => (· % ·)
  | .pow => (· ^ ·) | .gcd => Nat.gcd | .land => (· &&& ·) | .lor => (· ||| ·) | .xor => (· ^^^ ·)
  | .shl => (· <<< ·) | .shr => (· >>> ·)

/-- As on `Nat`, except that subtraction wraps around and shifts are taken modulo the width. -/
def BinOp.evalUInt (bits : Nat) : BinOp → Nat → Nat → Nat
  | .sub, a, b => 2 ^ bits - b + a
  | .shl, a, b => a <<< (b % bits)
  | .shr, a, b => a >>> (b % bits)
  | op, a, b => op.eval a b

def Cmp.eval : Cmp → Nat → Nat → Bool
  | .eq, a, b => a = b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b

def Prim.eval (p : Prim) (args : List Val) : Except CoreTrap Val :=
  match args with
  | [x] =>
    match p with
    | .natLog2 => return .nat (← x.nat?).log2
    | .natPred => return .nat (← x.nat?).pred
    | .uintNot ty => return .ofNat ty (2 ^ ty.bits - 1 - (← x.uint? ty))
    | .uintNeg ty => return .ofNat ty (2 ^ ty.bits - (← x.uint? ty))
    | .uintLog2 ty => return .ofNat ty (← x.uint? ty).log2
    | .uintOfNat ty => return .ofNat ty (← x.nat?)
    | .uintToNat ty => return .nat (← x.uint? ty)
    | .uintCast src dst => return .ofNat dst (← x.uint? src)
    | .platformBits => return .nat IntTy.usize.bits
    | .last 1 => return x
    | .strOfList => return .str (.ofList (← (← x.list?).mapM Val.char?))
    | .strLength => return .nat (← x.str?).length
    | .strByteSize => return .nat (← x.str?).utf8ByteSize
    | .strHash => return .uint .u64 (← x.str?).hash.toNat
    | .strOfUSize => return .str (Nat.repr (← x.uint? .usize))
    | .arrOfList => return .array (← x.list?).toArray
    | .arrToList => return .ofList (← x.array?).toList
    -- The argument is only a hint of how large the array will get.
    | .arrEmpty => do let _ ← x.nat?; return .array #[]
    | .arrSize => return .nat (← x.array?).size
    | .arrUSize => return .ofNat .usize (← x.array?).size
    | .arrPop => return .array (← x.array?).pop
    | _ => throw .primArity
  | [x, y] =>
    match p with
    | .natBin op => return .nat (op.eval (← x.nat?) (← y.nat?))
    | .natCmp op => return .bool (op.eval (← x.nat?) (← y.nat?))
    | .uintBin ty op => return .ofNat ty (op.evalUInt ty.bits (← x.uint? ty) (← y.uint? ty))
    | .uintCmp ty op => return .bool (op.eval (← x.uint? ty) (← y.uint? ty))
    | .boolAnd => return .bool ((← x.uint? .u8) != 0 && (← y.uint? .u8) != 0)
    | .boolOr => return .bool ((← x.uint? .u8) != 0 || (← y.uint? .u8) != 0)
    | .last 2 => return y
    | .panic => do let _ ← y.str?; return x
    | .strAppend => return .str ((← x.str?) ++ (← y.str?))
    | .strPush => return .str ((← x.str?).push (← y.char?))
    | .strEq => return .bool ((← x.str?) == (← y.str?))
    | .strLt => return .bool (decide ((← x.str?) < (← y.str?)))
    | .strGet => return .char ((← y.pos?).get (← x.str?))
    | .strGet? =>
      return match (← y.pos?).get? (← x.str?) with
        | none => .ctor 0 []
        | some c => .ctor 1 [.char c]
    | .strNext => return .nat ((← y.pos?).next (← x.str?)).byteIdx
    | .strPrev => return .nat ((← y.pos?).prev (← x.str?)).byteIdx
    | .strAtEnd => return .bool ((← y.pos?).atEnd (← x.str?))
    | .strIsValidPos => return .bool ((← y.pos?).isValid (← x.str?))
    | .strGetFast => do
      let s ← x.str?; let p ← y.pos?
      if p.atEnd s then throw .outOfRange else return .char (p.get s)
    | .strNextFast => do
      let s ← x.str?; let p ← y.pos?
      if p.atEnd s then throw .outOfRange else return .nat (p.next s).byteIdx
    | .strGetByte ty => do
      match (← x.str?).toUTF8[← y.index? ty]? with
      | some b => return .uint .u8 b.toNat
      | none => throw .outOfRange
    | .arrReplicate => return .array (.replicate (← x.nat?) y)
    | .arrPush => return .array ((← x.array?).push y)
    | .arrGet ty => do
      match (← x.array?)[← y.index? ty]? with
      | some v => return v
      | none => throw .outOfRange
    | _ => throw .primArity
  | [x, y, z] =>
    match p with
    | .strSet => return .str ((← y.pos?).set (← x.str?) (← z.char?))
    | .strExtract => return .str ((← y.pos?).extract (← x.str?) (← z.pos?))
    | .strExtractFast => do
      let s ← x.str?; let b ← y.pos?; let e ← z.pos?
      if b.isValid s && e.isValid s then return .str (b.extract s e) else throw .outOfRange
    | .arrGetD => return (← y.array?)[← z.nat?]?.getD x
    | .arrSetD => return .array ((← x.array?).setIfInBounds (← y.nat?) z)
    | .arrSwapD => return .array ((← x.array?).swapIfInBounds (← y.nat?) (← z.nat?))
    | .arrSet ty => do
      let xs ← x.array?; let i ← y.index? ty
      if i < xs.size then return .array (xs.setIfInBounds i z) else throw .outOfRange
    | .arrSwap => do
      let xs ← x.array?; let i ← y.nat?; let j ← z.nat?
      if i < xs.size ∧ j < xs.size then return .array (xs.swapIfInBounds i j) else throw .outOfRange
    | _ => throw .primArity
  | [x, y, i, j, n] =>
    match p with
    | .strMemEq => do
      let a := (← x.str?).toUTF8; let b := (← y.str?).toUTF8
      let i ← i.nat?; let j ← j.nat?; let n ← n.nat?
      if i + n ≤ a.size ∧ j + n ≤ b.size then
        return .bool ((a.extract i (i + n)).data == (b.extract j (j + n)).data)
      else throw .outOfRange
    | _ => throw .primArity
  | _ => throw .primArity

/-- Enter `f` with exactly the arguments it expects. -/
def enter (prog : Program) (c : Cfg) (f : FnId) (args : List Val) : Act :=
  match prog[f]? with
  | none => .trap .unknownFn
  | some fn =>
    if args.length = fn.arity then
      -- The last argument is the most recent binding.
      .local { c with control := .run args.reverse [] fn.body }
    else .trap .arityMismatch

/-- Apply `f` to `args`; calls only once there are enough arguments. -/
def applyClosure (prog : Program) (c : Cfg) (f : Val) (args : List Val) : Act :=
  match f with
  | .clo fn held =>
    match prog[fn]? with
    | none => .trap .unknownFn
    | some d =>
      let all := held ++ args
      if all.length < d.arity then
        .local { c with control := .ret (.clo fn all) }
      else
        let rest := all.drop d.arity
        let stack := if rest.isEmpty then c.stack else .app rest :: c.stack
        enter prog { c with stack } fn (all.take d.arity)
  | _ => .trap .notClosure

/-- Evaluate `e` in `env`, binding its result in `b`. -/
def evalExpr (prog : Program) (t : TaskId) (c : Cfg) (env : List Val)
    (joins : List JoinPoint) (b : Body) (e : Expr) : Act :=
  let cont (v : Val) : Cfg := { c with control := .run (v :: env) joins b }
  let var (x : Var) (k : Val → Act) : Act :=
    match env[x]? with
    | some v => k v
    | none => .trap .unboundVar
  let vars (xs : List Var) (k : List Val → Act) : Act :=
    match lookups env xs with
    | some vs => k vs
    | none => .trap .unboundVar
  let callee : Cfg := { c with stack := .bind env joins b :: c.stack }
  match e with
  | .lit n => .local (cont (.nat n))
  | .uint ty n => .local (cont (.ofNat ty n))
  | .str s => .local (cont (.str s))
  | .erased => .local (cont .erased)
  | .ctor tag xs => vars xs fun vs => .local (cont (.ctor tag vs))
  | .proj i x => var x fun
    | .ctor _ fs =>
      match fs[i]? with
      | some v => .local (cont v)
      | none => .trap .fieldOutOfRange
    | _ => .trap .notCtor
  | .setField x i y => var x fun vx => var y fun v =>
    match vx with
    | .ctor tag fs =>
      if i < fs.length then .local (cont (.ctor tag (fs.set i v))) else .trap .fieldOutOfRange
    | _ => .trap .notCtor
  | .setTag x tag => var x fun
    | .ctor _ fs => .local (cont (.ctor tag fs))
    | _ => .trap .notCtor
  | .prim p xs => vars xs fun vs =>
    match p.eval vs with
    | .ok v => .local (cont v)
    | .error e => .trap e
  | .unbox ty x => var x fun v =>
    match v with
    | .uint ty' _ => if ty' = ty then .local (cont v) else .trap .notUInt
    | _ => .trap .notUInt
  | .fap f xs => vars xs fun vs => enter prog callee f vs
  | .pap f xs => vars xs fun vs =>
    match prog[f]? with
    | none => .trap .unknownFn
    | some d => if vs.length < d.arity then .local (cont (.clo f vs)) else .trap .arityMismatch
  | .ap x ys => var x fun f => vars ys fun vs =>
    .local { callee with control := .apply f vs }
  | .mkRef x => var x fun v =>
    .local { cont (.ref t c.refs.length) with refs := c.refs ++ [v] }
  | .getRef r => var r fun
    | .ref owner i =>
      if owner = t then
        match c.refs[i]? with
        | some v => .local (cont v)
        | none => .trap .danglingRef
      else .trap .foreignRef
    | _ => .trap .notRef
  | .setRef r x => var r fun vr => var x fun v =>
    match vr with
    | .ref owner i =>
      if owner = t then
        if i < c.refs.length then
          .local { cont .unit with refs := c.refs.set i v }
        else .trap .danglingRef
      else .trap .foreignRef
    | _ => .trap .notRef
  | .spawn x => var x fun f =>
    .spawn c.kids { control := .apply f [.unit] }
      { cont (.task (t.child c.kids)) with kids := c.kids + 1 }
  | .newPromise =>
    .newPromise c.proms { cont (.promise (t, c.proms)) with proms := c.proms + 1 }
  | .resolve p x => var p fun vp => var x fun v =>
    match vp with
    | .promise p => .resolve p v (cont .unit)
    | _ => .trap .notPromise
  | .await x => var x fun
    | .task u => .awaitTask u cont
    | .promise p => .awaitPromise p cont
    | _ => .trap .notAwaitable
  | .memo x => var x fun f =>
    match f.toData? with
    | some key => .memo key cont
    | none => .trap .notData

/-- The next action of task `t` in configuration `c`. -/
def act (prog : Program) (t : TaskId) (c : Cfg) : Act :=
  match c.control with
  | .ret v =>
    match c.stack with
    | [] => .finish v
    | .bind env joins b :: st =>
      .local { c with control := .run (v :: env) joins b, stack := st }
    | .app args :: st => .local { c with control := .apply v args, stack := st }
  | .apply f args => applyClosure prog c f args
  | .run env joins b =>
    match b with
    | .ret x =>
      match env[x]? with
      | some v => .local { c with control := .ret v }
      | none => .trap .unboundVar
    | .bind e b => evalExpr prog t c env joins b e
    | .join arity jp b =>
      .local { c with control := .run env (.mk env arity jp joins :: joins) b }
    | .jmp j ys =>
      match joins[j]?, lookups env ys with
      | some (.mk env' arity jp joins'), some vs =>
        if vs.length = arity then
          .local { c with control := .run (vs.reverse ++ env') joins' jp }
        else .trap .arityMismatch
      | none, _ => .trap .unknownJoin
      | _, none => .trap .unboundVar
    | .case x alts dflt =>
      let branch (tag : Nat) : Act :=
        match (alts.lookup tag).or dflt with
        | some b => .local { c with control := .run env joins b }
        | none => .trap .noAlternative
      match env[x]? with
      | some (.ctor tag _) => branch tag
      | some (.uint _ n) => branch n
      | some _ => .trap .notCtor
      | none => .trap .unboundVar
    | .unreachable => .trap .unreachable
    | .missing name => .trap (.missing name)

def lang (prog : Program) : Lang where
  Cfg := Cfg
  Val := Val
  Err := CoreTrap
  Key := Data
  act := act prog
  memoCfg key := { control := .apply key.toVal [.unit] }

/-- Start by calling function `f`. -/
def initial (prog : Program) (f : FnId) (args : List Val) : State (lang prog) :=
  .init (L := lang prog) { control := .apply (.clo f []) args }

/-! ## Reference isolation -/

/-- Reading a reference of another task traps, whatever else is going on. -/
theorem getRef_foreign (prog : Program) (t : TaskId) (c : Cfg) (env : List Val)
    (joins : List JoinPoint) (b : Body)
    (r : Var) (owner : TaskId) (i : Nat) (hr : env[r]? = some (.ref owner i)) (h : owner ≠ t)
    (hc : c.control = .run env joins (.bind (.getRef r) b)) :
    act prog t c = .trap .foreignRef := by
  simp [act, hc, evalExpr, hr, h]

/-- Writing a reference of another task traps. -/
theorem setRef_foreign (prog : Program) (t : TaskId) (c : Cfg) (env : List Val)
    (joins : List JoinPoint) (b : Body)
    (r x : Var) (owner : TaskId) (i : Nat) (v : Val) (hr : env[r]? = some (.ref owner i))
    (hx : env[x]? = some v) (h : owner ≠ t)
    (hc : c.control = .run env joins (.bind (.setRef r x) b)) :
    act prog t c = .trap .foreignRef := by
  simp [act, hc, evalExpr, hr, hx, h]

end LeanMachine.Core
