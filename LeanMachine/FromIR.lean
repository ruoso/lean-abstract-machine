import Lean
import LeanMachine.Core
import LeanMachine.Links

/-!
# Translation from Lean's compiler IR (spec section 8)

Takes compiled declarations and everything they call, and produces a core program.

* Reference counts are dropped. Where a value is used for the last time is worked
  out here, and that use moves it.
* `isShared` answers yes, so a program always takes the path that copies.
* `f._boxed` is the same function as `f`, and `box` only checks a type.
* Whatever is not supported becomes a trap that names it.
-/

namespace LeanMachine.FromIR

open Lean (Name Environment)
open Lean.IR
open LeanMachine.Core (Prim Sys IntTy Body Fn Program FnId Var Val)

/-- Why part of a function cannot be translated. -/
abbrev Reason := String

def intTy? : IRType → Option IntTy
  | .uint8 => some .u8
  | .uint16 => some .u16
  | .uint32 => some .u32
  | .uint64 => some .u64
  | .usize => some .usize
  | _ => none

/-- What stands in for a C function. -/
inductive Impl where
  | prim (p : Prim)
  | sys (op : Sys)
  /-- The same, given only some of the arguments, in this order. -/
  | sysWith (op : Sys) (args : List Nat)
  | arrGetD | force | wait | thread
  /-- A Lean function, compiled to run on the machine. -/
  | lean (f : Name)

/-- The machine's operations, by the name of the C function that implements each in Lean. -/
def operations : List (String × Impl) :=
  let tys := [("uint8", IntTy.u8), ("uint16", .u16), ("uint32", .u32), ("uint64", .u64),
    ("usize", .usize)]
  let sints := [("int8", IntTy.u8), ("int16", .u16), ("int32", .u32), ("int64", .u64),
    ("isize", .usize)]
  let bin : List (String × Core.BinOp) := [("add", .add), ("sub", .sub), ("mul", .mul),
    ("div", .div), ("mod", .mod), ("land", .land), ("lor", .lor)]
  let cmp : List (String × Core.Cmp) := [("dec_eq", .eq), ("dec_lt", .lt), ("dec_le", .le)]
  let natBin : List (String × Core.BinOp) := bin ++ [("pow", .pow), ("gcd", .gcd),
    ("lxor", .xor), ("shiftl", .shl), ("shiftr", .shr), ("div_exact", .div)]
  let uintBin : List (String × Core.BinOp) := bin ++ [("xor", .xor), ("shift_left", .shl),
    ("shift_right", .shr)]
  let intBin : List (String × Core.IntOp) := [("add", .add), ("sub", .sub), ("mul", .mul),
    ("div", .tdiv), ("div_exact", .tdiv), ("mod", .tmod), ("ediv", .ediv), ("emod", .emod)]
  let floatBin : List (String × Core.FloatOp) :=
    [("add", .add), ("sub", .sub), ("mul", .mul), ("div", .div)]
  let prims : List (String × Prim) :=
    natBin.map (fun (n, op) => (s!"lean_nat_{n}", .natBin op)) ++
    cmp.map (fun (n, op) => (s!"lean_nat_{n}", .natCmp op)) ++
    intBin.map (fun (n, op) => (s!"lean_int_{n}", .intBin op)) ++
    cmp.map (fun (n, op) => (s!"lean_int_{n}", .intCmp op)) ++
    floatBin.map (fun (n, op) => (s!"lean_float_{n}", .floatBin op)) ++
    floatBin.map (fun (n, op) => (s!"lean_float32_{n}", .float32Bin op)) ++
    tys.flatMap (fun (s, ty) =>
      uintBin.map (fun (n, op) => (s!"lean_{s}_{n}", .uintBin ty op)) ++
      cmp.map (fun (n, op) => (s!"lean_{s}_{n}", .uintCmp ty op)) ++
      tys.map (fun (s', ty') => (s!"lean_{s}_to_{s'}", .uintCast ty ty')) ++
      [(s!"lean_{s}_complement", .uintNot ty), (s!"lean_{s}_neg", .uintNeg ty),
       (s!"lean_{s}_log2", .uintLog2 ty), (s!"lean_{s}_of_nat", .uintOfNat ty),
       (s!"lean_{s}_of_nat_mk", .uintOfNat ty), (s!"lean_{s}_to_nat", .uintToNat ty),
       (s!"lean_bool_to_{s}", .uintCast .u8 ty)]) ++
    sints.flatMap (fun (s, ty) =>
      uintBin.map (fun (n, op) => (s!"lean_{s}_{n}", .sintBin ty op)) ++
      [(s!"lean_{s}_dec_eq", .uintCmp ty .eq), (s!"lean_{s}_dec_lt", .sintCmp ty .lt),
       (s!"lean_{s}_dec_le", .sintCmp ty .le), (s!"lean_{s}_complement", .uintNot ty),
       (s!"lean_{s}_neg", .uintNeg ty), (s!"lean_{s}_of_nat", .uintOfNat ty),
       (s!"lean_{s}_of_int", .sintOfInt ty), (s!"lean_{s}_to_int", .sintToInt ty)]) ++
    [("lean_int64_to_int_sint", .sintToInt .u64),
     ("lean_nat_log2", .natLog2), ("lean_nat_pred", .natPred), ("lean_nat_powmod", .natPowMod),
     ("lean_nat_to_int", .intOfNat), ("lean_int_neg_succ_of_nat", .intNegSucc),
     ("lean_int_neg", .intNeg), ("lean_nat_abs", .intNatAbs),
     ("lean_float_negate", .floatNeg), ("lean_float_isnan", .floatIsNaN),
     ("lean_float_isinf", .floatIsInf), ("lean_float_of_bits", .floatOfBits),
     ("lean_float_to_bits", .floatToBits), ("lean_float_to_string", .floatToString),
     ("lean_float_to_uint64", .floatToU64), ("lean_uint64_to_float", .floatOfU64),
     ("lean_float_beq", .floatCmp .eq), ("lean_float_decLt", .floatCmp .lt),
     ("lean_float_decLe", .floatCmp .le), ("round", .floatRound), ("pow", .floatPow),
     ("lean_float32_negate", .float32Neg), ("lean_float32_of_bits", .float32OfBits),
     ("lean_float32_to_bits", .float32ToBits), ("lean_uint64_to_float32", .float32OfU64),
     ("lean_strict_and", .boolAnd), ("lean_strict_or", .boolOr),
     ("lean_uint64_mix_hash", .mixHash), ("lean_uint32_mix_hash", .mixHash32),
     ("lean_obj_tag_nat", .tag), ("lean_name_eq", .nameEq),
     ("lean_machine_expr_eqv", .exprEq false), ("lean_machine_expr_equal", .exprEq true),
     ("lean_string_mk", .strOfList), ("lean_string_append", .strAppend),
     ("lean_string_push", .strPush), ("lean_string_length", .strLength),
     ("lean_string_utf8_byte_size", .strByteSize), ("lean_string_dec_eq", .strEq),
     ("lean_string_dec_lt", .strLt), ("lean_string_compare", .strCompare),
     ("lean_string_hash", .strHash),
     ("lean_string_utf8_get", .strGet), ("lean_string_utf8_get_bang", .strGet),
     ("lean_string_utf8_get_opt", .strGet?), ("lean_string_utf8_get_fast", .strGetFast),
     ("lean_string_utf8_next", .strNext), ("lean_string_utf8_next_fast", .strNextFast),
     ("lean_string_utf8_prev", .strPrev), ("lean_string_utf8_at_end", .strAtEnd),
     ("lean_string_utf8_set", .strSet), ("lean_string_utf8_extract", .strExtract),
     ("lean_string_utf8_extract_fast", .strExtractFast),
     ("lean_string_is_valid_pos", .strIsValidPos), ("lean_string_get_byte_fast", .strGetByte none),
     ("lean_string_uget_byte_fast", .strGetByte (some .usize)), ("lean_string_memcmp", .strMemEq),
     ("lean_string_of_usize", .strOfUSize), ("lean_string_mark_linear", .last 1),
     ("lean_string_propagate_mark", .last 2), ("lean_string_to_utf8", .strToBytes),
     ("lean_string_from_utf8_unchecked", .strOfBytes), ("lean_string_validate_utf8", .bytesValid),
     ("lean_array_mk", .arrOfList), ("lean_array_to_list", .arrToList),
     ("lean_mk_empty_array_with_capacity", .arrEmpty), ("lean_mk_array", .arrReplicate),
     ("lean_array_get_size", .arrSize), ("lean_array_size", .arrUSize),
     ("lean_array_push", .arrPush), ("lean_array_pop", .arrPop),
     ("lean_array_set", .arrSetD), ("lean_array_swap", .arrSwapD),
     ("lean_array_fget", .arrGet none), ("lean_array_fget_borrowed", .arrGet none),
     ("lean_array_uget", .arrGet (some .usize)), ("lean_array_uget_borrowed", .arrGet (some .usize)),
     ("lean_array_fset", .arrSet none), ("lean_array_uset", .arrSet (some .usize)),
     ("lean_array_fswap", .arrSwap), ("lean_array_mark_linear", .last 1),
     ("lean_array_propagate_mark", .last 2),
     ("lean_byte_array_mk", .bytesOfArray), ("lean_mk_empty_byte_array", .bytesEmpty),
     ("lean_byte_array_size", .bytesSize), ("lean_byte_array_push", .bytesPush),
     ("lean_byte_array_fget", .bytesGet none), ("lean_byte_array_uget", .bytesGet (some .usize)),
     ("lean_byte_array_get", .bytesGetD), ("lean_byte_array_set", .bytesSetD),
     ("lean_byte_array_copy_slice", .bytesCopySlice),
     -- These only advise Lean's runtime.
     ("lean_runtime_mark_persistent", .last 1), ("lean_void_mk", .last 1),
     ("lean_expr_data", .firstScalar),
     -- For the interpreter in `Eval.lean`.
     ("lean_machine_tag", .tag), ("lean_machine_field", .objField),
     ("lean_machine_set_field", .objSetField), ("lean_machine_set_tag", .objSetTag),
     ("lean_machine_scalar", .objScalar), ("lean_machine_set_scalar", .objSetScalar),
     -- For writing compiled files, in `Support.lean`.
     ("lean_machine_shape", .shape)]
  let sys : List (String × Sys) :=
    [("lean_st_mk_ref", .mkRef), ("lean_st_ref_get", .getRef), ("lean_st_ref_put", .setRef),
     ("lean_st_ref_set", .setRef), ("lean_st_ref_take", .takeRef), ("lean_st_ref_swap", .swapRef),
     ("lean_mk_thunk", .mkThunk), ("lean_thunk_pure", .thunkPure), ("lean_ptr_addr", .addr),
     ("lean_task_pure", .threadPure), ("lean_io_promise_new", .newCell),
     ("lean_io_promise_resolve", .resolveCell), ("lean_io_get_task_state", .threadState),
     ("lean_panic_fn_borrowed", .panic), ("lean_panic_fn", .panic),
     ("lean_machine_output", .output), ("lean_machine_write", .writeFile), ("lean_machine_ask_file", .askFile),
     ("lean_machine_find_function", .findFunction), ("lean_machine_ctor", .mkCtor), ("lean_machine_instantiate", .instantiate),
     ("lean_machine_leaves", .leaves), ("lean_machine_replace_leaves", .replaceLeaves),
     ("lean_machine_cache_find", .cacheFind), ("lean_machine_cache_add", .cacheAdd), ("lean_io_initializing", .initializing)]
  prims.map (fun (n, p) => (n, .prim p)) ++ sys.map (fun (n, op) => (n, .sys op)) ++
  -- Priorities and the other hints to Lean's scheduler are ignored.
  [("lean_task_spawn", .sysWith .threadSpawn [0]), ("lean_task_map", .sysWith .threadMap [0, 1]),
   ("lean_task_bind", .sysWith .threadBind [1, 0]), ("lean_io_as_task", .sysWith .threadSpawn [0]),
   ("lean_io_map_task", .sysWith .threadMapIO [0, 1]),
   ("lean_io_bind_task", .sysWith .threadBindIO [1, 0]),
   ("lean_array_get", .arrGetD), ("lean_array_get_borrowed", .arrGetD),
   ("lean_thunk_get_own", .force), ("lean_thunk_get", .force),
   ("lean_task_get_own", .wait), ("lean_task_get", .wait), ("lean_io_wait", .wait),
   ("lean_io_promise_result_opt", .prim .promiseResult), ("lean_io_get_tid", .thread)] ++
  links.map (fun (n, f) => (n, .lean f))

def operationTable : Std.HashMap String Impl := .ofList operations

/-- The function a name refers to, ignoring the boxed version. -/
def target : Name → Name
  | .str n "_boxed" => n
  | n => n

/-- Where to find code. -/
structure Source where
  decl? : Name → Option Decl
  /-- The Lean function exported under a C name. -/
  exported? : String → Option Name := fun _ => none

/-- What a C function is, if the machine supports it. -/
def Source.impl? (src : Source) (c : String) : Option Impl :=
  operationTable[c]? <|> (src.exported? c).map .lean

/-- The C name behind an external declaration. -/
def cName? : Decl → Option String
  | .extern (ext := ext) .. =>
    match Lean.getExternEntryFor ext `c with
    | some (.standard _ f) => some f
    | _ => none
  | _ => none

/-- The functions a body calls or makes closures of. -/
partial def callees (b : FnBody) (acc : Array Name := #[]) : Array Name :=
  match b with
  | .vdecl _ _ e b =>
    callees b <| match e with
      | .fap f _ | .pap f _ => acc.push (target f)
      | _ => acc
  | .jdecl _ _ v b => callees b (callees v acc)
  | .case _ _ _ alts => alts.foldl (fun acc a => callees a.body acc) acc
  | b => if b.isTerminal then acc else callees b.body acc

def isErasedArg : Arg → Bool
  | .erased => true
  | .var _ => false

/-- Whether an erased value might be needed. -/
partial def usesErased : FnBody → Bool
  | .vdecl _ _ e b =>
    (match e with
      | .ctor _ ys | .fap _ ys | .pap _ ys | .reuse _ _ _ ys | .ap _ ys => ys.any isErasedArg
      | _ => false) || usesErased b
  | .jdecl _ _ v b => usesErased v || usesErased b
  | .set _ _ y b => isErasedArg y || usesErased b
  | .case _ _ _ alts => alts.any (usesErased ·.body)
  | .ret y => isErasedArg y
  | .jmp _ ys => ys.any isErasedArg
  | .unreachable => false
  | b => usesErased b.body

/-- A set of IR variables, as a bit mask. -/
abbrev Vars := Nat

def Vars.has (s : Vars) (x : VarId) : Bool := s.testBit x.idx
def Vars.add (s : Vars) (x : VarId) : Vars := if s.has x then s else s ||| (1 <<< x.idx)
def Vars.remove (s : Vars) (x : VarId) : Vars := if s.has x then s ^^^ (1 <<< x.idx) else s

/-- A translated body, and what it needs. -/
structure Code where
  body : Body
  /-- The variables it uses. -/
  live : Vars
  /-- Variables that will not be used again, but still hold a value. They are
  forgotten at their last use, or failing that by a `drop`. -/
  dead : Vars := 0
  /-- Whether it may call something. -/
  calls : Bool := false

/-- What the translation of a body needs to know. -/
structure Scope where
  src : Source
  ids : Name → Option FnId
  /-- The binding that holds each IR variable. -/
  level : Std.TreeMap Index Nat := {}
  /-- How many bindings there are. -/
  depth : Nat := 0
  erased : Option Nat := none
  /-- Fields taken from an object. The IR does not count these references, so it does not say
  where they end either. -/
  fields : Vars := 0
  /-- The join points in scope, most recent first, with the variables each uses. -/
  joins : List (Index × Vars) := []
  /-- The fields read so far: the object, the field's number, and the variable it is in. -/
  projs : List (VarId × Nat × VarId) := []
  /-- The answers of `isShared`, each with the object asked about. -/
  shared : List (VarId × VarId) := []
  /-- The join points in scope, as the IR has them. -/
  irJoins : List (Index × Array Param × FnBody) := []

def Scope.push (s : Scope) (x : VarId) : Scope :=
  { s with level := s.level.insert x.idx s.depth, depth := s.depth + 1 }

def Scope.lvl (s : Scope) (x : VarId) : Except Reason Nat :=
  match s.level[x.idx]? with
  | some i => .ok i
  | none => .error s!"unbound variable x_{x.idx}"

/-- A use of `x` before code that uses the variables `live`. -/
def Scope.var (s : Scope) (live : Vars) (x : VarId) : Except Reason Var :=
  return ⟨← s.lvl x, !live.has x⟩

def Scope.arg (s : Scope) (live : Vars) : Arg → Except Reason Var
  | .var x => s.var live x
  | .erased =>
    match s.erased with
    | some i => .ok ⟨i, false⟩
    | none => .error "no erased value in scope"

def Scope.args (s : Scope) (live : Vars) (xs : Array Arg) : Except Reason (Array Var) :=
  xs.mapM (s.arg live)

def Scope.fn (s : Scope) (f : Name) : Except Reason FnId :=
  match s.ids (target f) with
  | some i => .ok i
  | none => .error s!"unknown function {f}"

/-- The bodies end in `drop`s of the variables in `dead`. -/
def Scope.drops (s : Scope) (c : Code) : Except Reason Code := do
  if c.dead = 0 then return c
  let mut b := c.body
  let mut rest := c.dead
  while rest ≠ 0 do
    let i := rest.log2
    rest := rest ^^^ (1 <<< i)
    if let some l := s.level[i]? then b := .drop l b
  return { c with body := b, dead := 0 }

/-- Which parameters of a C function it is really given: not types, proofs or the world token. -/
def isPassed (p : Param) : Bool :=
  match p.ty with
  | .erased | .void => false
  | _ => true

/-- The call of a C function that the machine implements itself. -/
def operation (i : Impl) (xs : Array Var) : Option Core.Expr :=
  match i, xs with
  | .prim p, _ => some (.prim p xs)
  | .sys op, _ => some (.sys op xs)
  | .sysWith op is, _ => (is.mapM (xs[·]?)).map fun ys => .sys op ys.toArray
  | .arrGetD, #[d, a, i] => some (.arrGetD d a i)
  | .force, #[x] => some (.force x)
  | .wait, #[x] => some (.wait x)
  | .thread, #[] => some .thread
  | _, _ => none

def exprVars : Expr → Array Arg
  | .ctor _ ys | .fap _ ys | .pap _ ys => ys
  | .reuse y _ _ ys | .ap y ys => ys.push (.var y)
  | .proj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y | .isShared y => #[.var y]
  | .reset _ _ => #[]
  | .lit _ => #[]

def addArgs (live : Vars) (ys : Array Arg) : Vars :=
  ys.foldl (fun s a => match a with | .var x => s.add x | .erased => s) live

def ctor (s : Scope) (live : Vars) (ty : IRType) (i : CtorInfo) (ys : Array Arg) :
    Except Reason Core.Expr := do
  match intTy? ty with
  | some ty => return .lit (.ofNat ty i.cidx)
  | none =>
    let scalars := 8 * i.usize + i.ssize
    if ys.isEmpty && scalars = 0 then return .lit (.ctor i.cidx #[])
    return .ctor i.cidx (← s.args live ys) scalars

def expr (s : Scope) (live : Vars) (ty : IRType) : Expr → Except Reason Core.Expr
  | .ctor i ys => ctor s live ty i ys
  | .reset .. => return .lit .erased
  | .reuse _ i _ ys => ctor s live ty i ys
  | .proj i x => return .proj i (← s.var live x)
  | .uproj n x => return .getScalar .usize n 0 (← s.var live x)
  | .sproj n o x =>
    match ty, intTy? ty with
    | _, some ty => return .getScalar ty n o (← s.var live x)
    | .float, _ => return .getFloat n o (← s.var live x)
    | _, _ => throw "scalar field of an unsupported type"
  | .fap f ys => do
    let f := target f
    if let some d := s.src.decl? f then
      if let some i := (cName? d).bind s.src.impl? then
        let passed := (ys.zip d.params).filterMap fun (y, p) => if isPassed p then some y else none
        if passed.any isErasedArg then
          if s.erased.isNone then throw "no erased value in scope"
        if let some e := operation i (← s.args live passed) then return e
    if ys.isEmpty then return .const (← s.fn f)
    return .fap (← s.fn f) (← s.args live ys)
  | .pap f ys => return .pap (← s.fn f) (← s.args live ys)
  | .ap f ys => return .ap (← s.var live f) (← s.args live ys)
  | .box ty x =>
    match intTy? ty with
    | some ty => return .unbox ty (← s.var live x)
    | none => return .prim (.last 1) #[← s.var live x]
  | .unbox x =>
    match intTy? ty with
    | some ty => return .unbox ty (← s.var live x)
    | none => return .prim (.last 1) #[← s.var live x]
  | .lit (.num n) =>
    match ty, intTy? ty with
    | _, some ty => return .lit (.ofNat ty n)
    | .float, _ | .float32, _ => throw "float literal"
    | _, none => return .lit (.nat n)
  | .lit (.str s) => return .lit (.str s)
  | .isShared x => return .sys .isShared #[← s.var live x]

def isCall : Expr → Bool
  | .fap .. | .ap .. => true
  | _ => false

/-- Whether `e` takes a reference of its own to `y`, by the IR's counting. -/
def consumesIn (src : Source) (y : VarId) : Expr → Bool
  | .ctor _ ys | .reuse _ _ _ ys | .pap _ ys => ys.any (· == .var y)
  | .ap f ys => f == y || ys.any (· == .var y)
  | .fap f ys =>
    let ps := (src.decl? f).map (·.params) |>.getD #[]
    (List.range ys.size).any fun k => ys[k]! == .var y && !((ps[k]?.map (·.borrow)).getD false)
  | _ => false

/-- What the IR does first with `y`, on each path of `b`: whether some path counts another reference
to it first (`inc`), and whether every path gives up its reference (it consumes or `dec`s it). A
path that does neither keeps it in its object, where Lean leaves out writing it back.
Jumps are followed into the join points, at most `fuel` deep; where it is not known, it counts as
`inc`. -/
partial def fate (src : Source) (y : VarId) (joins : List (Index × Array Param × FnBody)) (fuel : Nat) :
    FnBody → Bool × Bool
  | .inc x _ _ _ b => if x == y then (true, false) else fate src y joins fuel b
  | .dec x _ _ _ b => if x == y then (false, true) else fate src y joins fuel b
  | .vdecl _ _ e b => if consumesIn src y e then (false, true) else fate src y joins fuel b
  | .set _ _ v b => if v == .var y then (false, true) else fate src y joins fuel b
  | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b | .del _ b => fate src y joins fuel b
  | .jdecl j xs v b => fate src y ((j.idx, xs, v) :: joins) fuel b
  | .case _ _ _ alts =>
    alts.foldl (fun (i, c) a => let (i', c') := fate src y joins fuel a.body; (i || i', c && c')) (false, true)
  | .ret v => (false, v == .var y)
  | .jmp j ys =>
    match joins.find? (·.1 == j.idx) with
    | some (_, ps, v) =>
      if (List.range ys.size).any fun k => ys[k]! == .var y && !((ps[k]?.map (·.borrow)).getD false) then
        (false, true)
      else if fuel = 0 then (true, false)
      else fate src y joins (fuel - 1) v
    | none => (true, false)
  | .unreachable => (false, true)

partial def body (s : Scope) : FnBody → Except Reason Code
  | .vdecl x ty e b => do
    let inner := s.push x
    let inner := if e matches .proj .. then { inner with fields := inner.fields.add x } else inner
    let inner := match e with
      | .proj i y => { inner with projs := (y, i, x) :: inner.projs }
      | .isShared y => { inner with shared := (x, y) :: inner.shared }
      | _ => inner
    let c ← body inner b
    -- A value that is never used is forgotten at once.
    let c := if c.dead.has x then
        { c with body := .drop s.depth c.body, dead := c.dead.remove x }
      else c
    let live := c.live.remove x
    let ys := exprVars e
    let used := addArgs 0 ys
    let dead := match e with
      | .reset _ y => if live.has y then c.dead else c.dead.add y
      | _ => c.dead
    return { body := .bind (← expr s live ty e) c.body, live := live ||| used,
             dead := dead ^^^ (dead &&& used), calls := isCall e || c.calls }
  | .jdecl j xs v b => do
    let ir := v
    let inner := xs.foldl (fun s x => s.push x.x) s
    let v ← body inner v >>= inner.drops
    let live := xs.foldl (fun l x => l.remove x.x) v.live
    let c ← body { s with joins := (j.idx, live) :: s.joins, irJoins := (j.idx, xs, ir) :: s.irJoins } b
    return { c with body := .join xs.size v.body c.body, calls := v.calls || c.calls }
  | .set x i y b => do
    let c ← body s b
    let live := c.live.add x
    let used := addArgs 0 #[y]
    return { c with
             body := .setField (← s.lvl x) i (← s.arg live y) c.body, live := live ||| used,
             dead := (c.dead ^^^ (c.dead &&& used)).remove x }
  | .uset x n y b => scalar s x n 0 8 y b
  | .sset x n o y ty b => do
    let width ← match ty, intTy? ty with
      | _, some ty => pure ty.bytes
      | .float, _ => pure 8
      | .float32, _ => pure 4
      | _, _ => throw "scalar field of an unsupported type"
    scalar s x n o width y b
  | .setTag x tag b => do
    let c ← body s b
    return { c with body := .setTag (← s.lvl x) tag c.body, live := c.live.add x, dead := c.dead.remove x }
  | .inc _ _ _ _ b => body s b
  | .dec x _ _ _ b | .del x b => do
    let c ← body s b
    return if c.live.has x then c else { c with dead := c.dead.add x }
  | .case _ x _ alts => do
    let i ← s.lvl x
    let mut branches := #[]
    let mut dflt := none
    -- Where nothing else refers to the object that `isShared` asked about, Lean's code moves to
    -- their variables the fields it read and does not count again: these are emptied, so that they
    -- are not shared. The fields that it keeps there, only borrowed, stay.
    let owner := (s.shared.find? (·.1 == x)).map (·.2)
    let codes ← alts.mapM fun alt => do
      match owner, alt with
      | some o, .ctor c b =>
        if c.cidx != 0 then body s b else do
        let moved := s.projs.filter fun (o', _, y) =>
          o' == o && let (i, c) := fate s.src y s.irJoins 8 b; c && !i
        let fs := (moved.map (·.2.1)).eraseDups
        if fs.isEmpty then body s b else do
        let e := s.depth
        let c ← body { s with depth := s.depth + 1 } b
        let lo ← s.lvl o
        let set := fs.foldl (fun r f => Body.setField lo f ⟨e, false⟩ r) c.body
        pure { c with body := .bind (.lit .erased) set, live := c.live.add o }
      | _, _ => body s alt.body
    let live : Vars := codes.foldl (· ||| ·.live) 0
    for alt in alts, c in codes do
      -- A field that only other branches use would be shared during the calls of this one, and
      -- so be copied when it is updated.
      let unused := (live &&& s.fields) ^^^ (live &&& s.fields &&& c.live)
      let c ← s.drops (if c.calls then { c with dead := c.dead ||| unused } else c)
      match alt with
      | .ctor i _ => branches := branches.push (i.cidx, c.body)
      | .default _ => dflt := some c.body
    return { body := .case i branches.toList dflt, live := live.add x,
             calls := codes.any (·.calls) }
  | .ret x => return { body := .ret (← s.arg 0 x), live := addArgs 0 #[x] }
  | .jmp j ys => do
    let rec find (k : Nat) : List (Index × Vars) → Except Reason (Nat × Vars)
      | [] => throw s!"unknown join point block_{j.idx}"
      | (i, l) :: js => if i == j.idx then return (k, l) else find (k + 1) js
    let (k, live) ← find 0 s.joins
    return { body := .jmp k (← s.args live ys), live := addArgs live ys }
  | .unreachable => return { body := .unreachable, live := 0 }
where
  scalar (s : Scope) (x : VarId) (n o width : Nat) (y : VarId) (b : FnBody) : Except Reason Code := do
    let c ← body s b
    let live := c.live.add x
    return { c with
             body := .setScalar (← s.lvl x) n o width (← s.var live y) c.body, live := live.add y,
             dead := (c.dead.remove x).remove y }

/-- Translate one declaration, with the reason if it is not supported. -/
def decl (src : Source) (ids : Name → Option FnId) (d : Decl) : Fn × Option Reason :=
  let arity := d.params.size
  let missing (why : Reason) : Fn × Option Reason :=
    let name := s!"{d.name}: {why}"
    (⟨arity, .missing name⟩, some name)
  let ok (b : Body) : Fn × Option Reason := (⟨arity, b⟩, none)
  match d with
  | .extern .. =>
    match cName? d with
    | none => missing "extern without a C function"
    | some c =>
      let passed := (Array.range arity).filter fun i => (d.params[i]?.map isPassed).getD false
      match src.impl? c with
      | none => missing c
      | some (.lean f) =>
        -- Give the function the same arguments; it may have other erased parameters.
        match src.decl? f, ids f with
        | some g, some id =>
          let ps := g.params
          if (ps.filter isPassed).size ≠ passed.size then missing s!"{c} has other parameters"
          else
            let (xs, _) := ps.foldl (init := (#[], 0)) fun (xs, k) p =>
              if isPassed p then (xs.push (⟨passed[k]!, true⟩ : Var), k + 1)
              else (xs.push ⟨arity, false⟩, k)
            ok <| .bind (.lit .erased) <|
              .bind (if xs.isEmpty then .const id else .fap id xs) (.ret ⟨arity + 1, true⟩)
        | _, _ => missing s!"{c}: no code for {f}"
      | some i =>
        match operation i (passed.map (⟨·, true⟩)) with
        | some e => ok (.bind e (.ret ⟨arity, true⟩))
        | none => missing c
  -- Lean uses this body for declarations implemented some other way.
  | .fdecl (body := .unreachable) .. => missing "no compiled body"
  | .fdecl (xs := xs) (body := b) .. =>
    let s : Scope := xs.foldl (fun s x => s.push x.x) { src, ids }
    let erased := usesErased b
    let s := if erased then { s with erased := some s.depth, depth := s.depth + 1 } else s
    match body s b >>= s.drops with
    | .ok c => ok (if erased then .bind (.lit .erased) c.body else c.body)
    | .error why => missing why

structure Result where
  /-- The roots come first, in order. -/
  program : Program
  names : Array Name
  /-- What was left out. Reaching any of these traps. -/
  missing : Array Reason

/-- Everything that `roots` can call, starting with `roots`. -/
def reachable (src : Source) (roots : Array Name) : Array Name × Std.HashMap Name FnId := Id.run do
  let mut ids : Std.HashMap Name FnId := {}
  let mut order := #[]
  for r in roots do
    unless ids.contains r do
      ids := ids.insert r order.size
      order := order.push r
  let mut i := 0
  while h : i < order.size do
    let next := match src.decl? order[i] with
      | some (.fdecl (body := b) ..) => callees b
      | some d =>
        match (cName? d).bind src.impl? with
        | some (.lean f) => #[f]
        | _ => #[]
      | none => #[]
    for n in next do
      unless ids.contains n do
        ids := ids.insert n order.size
        order := order.push n
    i := i + 1
  return (order, ids)

/-- Translate `roots` and everything they can call. -/
def translateAll (src : Source) (roots : Array Name) : Result := Id.run do
  let (order, ids) := reachable src roots
  let out := order.map fun n =>
    match src.decl? n with
    | some d => decl src (ids[·]?) d
    | none => (⟨0, .missing s!"{n}: no IR"⟩, some s!"{n}: no IR")
  return { program := out.map (·.1), names := order, missing := out.filterMap (·.2) }

/-- The code in an environment, as `#eval` would find it. -/
def Source.ofEnv (env : Environment) : Source := { decl? := findEnvDecl env }

def translate (env : Environment) (root : Name) : Except Reason Result := do
  let src := Source.ofEnv env
  let some _ := src.decl? root | throw s!"no IR for {root}"
  return translateAll src #[root]

end LeanMachine.FromIR
