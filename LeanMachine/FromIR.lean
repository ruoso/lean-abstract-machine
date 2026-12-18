import Lean
import LeanMachine.Core

/-!
# Translation from Lean's compiler IR (spec section 8)

Takes a compiled declaration and everything it calls from the environment, and
produces a core program.

* Reference counting (`inc`, `dec`, `del`) is dropped.
* `isShared` answers yes, so a program always takes the path that copies. The
  in-place path is still translated: `set` gives an updated copy, under the same name.
* `box` does nothing, so `f._boxed` is the same function as `f`.
* Whatever is not supported becomes a trap that names it.
-/

namespace LeanMachine.FromIR

open Lean (Name Environment)
open Lean.IR
open LeanMachine.Core (Prim IntTy Body Fn Program FnId Var)

/-- Why part of a function cannot be translated. -/
abbrev Reason := String

def intTy? : IRType → Option IntTy
  | .uint8 => some .u8
  | .uint16 => some .u16
  | .uint32 => some .u32
  | .uint64 => some .u64
  | .usize => some .usize
  | _ => none

/-- The primitives, by the name of the C function that implements each in Lean. -/
def prims : List (String × Prim) :=
  let tys := [("uint8", IntTy.u8), ("uint16", .u16), ("uint32", .u32), ("uint64", .u64),
    ("usize", .usize)]
  let bin : List (String × Core.BinOp) := [("add", .add), ("sub", .sub), ("mul", .mul),
    ("div", .div), ("mod", .mod), ("land", .land), ("lor", .lor)]
  let cmp : List (String × Core.Cmp) := [("dec_eq", .eq), ("dec_lt", .lt), ("dec_le", .le)]
  let natBin : List (String × Core.BinOp) := bin ++ [("pow", .pow), ("gcd", .gcd),
    ("lxor", .xor), ("shiftl", .shl), ("shiftr", .shr), ("div_exact", .div)]
  let uintBin : List (String × Core.BinOp) := bin ++ [("xor", .xor), ("shift_left", .shl),
    ("shift_right", .shr)]
  natBin.map (fun (n, op) => (s!"lean_nat_{n}", .natBin op)) ++
  cmp.map (fun (n, op) => (s!"lean_nat_{n}", .natCmp op)) ++
  [("lean_nat_log2", .natLog2), ("lean_nat_pred", .natPred)] ++
  tys.flatMap (fun (s, ty) =>
    uintBin.map (fun (n, op) => (s!"lean_{s}_{n}", .uintBin ty op)) ++
    cmp.map (fun (n, op) => (s!"lean_{s}_{n}", .uintCmp ty op)) ++
    tys.map (fun (s', ty') => (s!"lean_{s}_to_{s'}", .uintCast ty ty')) ++
    [(s!"lean_{s}_complement", .uintNot ty), (s!"lean_{s}_neg", .uintNeg ty),
     (s!"lean_{s}_log2", .uintLog2 ty), (s!"lean_{s}_of_nat", .uintOfNat ty),
     (s!"lean_{s}_of_nat_mk", .uintOfNat ty), (s!"lean_{s}_to_nat", .uintToNat ty),
     (s!"lean_bool_to_{s}", .uintCast .u8 ty)]) ++
  [("lean_strict_and", .boolAnd), ("lean_strict_or", .boolOr),
   ("lean_system_platform_nbits", .platformBits), ("lean_panic_fn_borrowed", .panic),
   ("lean_string_mk", .strOfList), ("lean_string_append", .strAppend),
   ("lean_string_push", .strPush), ("lean_string_length", .strLength),
   ("lean_string_utf8_byte_size", .strByteSize), ("lean_string_dec_eq", .strEq),
   ("lean_string_dec_lt", .strLt), ("lean_string_hash", .strHash),
   ("lean_string_utf8_get", .strGet), ("lean_string_utf8_get_bang", .strGet),
   ("lean_string_utf8_get_opt", .strGet?), ("lean_string_utf8_get_fast", .strGetFast),
   ("lean_string_utf8_next", .strNext), ("lean_string_utf8_next_fast", .strNextFast),
   ("lean_string_utf8_prev", .strPrev), ("lean_string_utf8_at_end", .strAtEnd),
   ("lean_string_utf8_set", .strSet), ("lean_string_utf8_extract", .strExtract),
   ("lean_string_utf8_extract_fast", .strExtractFast),
   ("lean_string_is_valid_pos", .strIsValidPos), ("lean_string_get_byte_fast", .strGetByte none),
   ("lean_string_uget_byte_fast", .strGetByte (some .usize)), ("lean_string_memcmp", .strMemEq),
   ("lean_string_of_usize", .strOfUSize), ("lean_string_mark_linear", .last 1),
   ("lean_string_propagate_mark", .last 2),
   ("lean_array_mk", .arrOfList), ("lean_array_to_list", .arrToList),
   ("lean_mk_empty_array_with_capacity", .arrEmpty), ("lean_mk_array", .arrReplicate),
   ("lean_array_get_size", .arrSize), ("lean_array_size", .arrUSize),
   ("lean_array_push", .arrPush), ("lean_array_pop", .arrPop),
   ("lean_array_get", .arrGetD), ("lean_array_get_borrowed", .arrGetD),
   ("lean_array_set", .arrSetD), ("lean_array_swap", .arrSwapD),
   ("lean_array_fget", .arrGet none), ("lean_array_fget_borrowed", .arrGet none),
   ("lean_array_uget", .arrGet (some .usize)), ("lean_array_uget_borrowed", .arrGet (some .usize)),
   ("lean_array_fset", .arrSet none), ("lean_array_uset", .arrSet (some .usize)),
   ("lean_array_fswap", .arrSwap), ("lean_array_mark_linear", .last 1),
   ("lean_array_propagate_mark", .last 2)]

/-- The function a name refers to, ignoring the boxed version. -/
def target : Name → Name
  | .str n "_boxed" => n
  | n => n

/-- The functions a body calls or makes closures of. -/
partial def callees : FnBody → List Name
  | .vdecl _ _ e b =>
    (match e with
      | .fap f _ | .pap f _ => [target f]
      | _ => []) ++ callees b
  | .jdecl _ _ v b => callees v ++ callees b
  | .case _ _ _ alts => alts.toList.flatMap (callees ·.body)
  | b => if b.isTerminal then [] else callees b.body

/-- Whether an expression uses the variable `x`. -/
def usedIn (x : VarId) : Expr → Bool
  | .ctor _ ys | .fap _ ys | .pap _ ys => inArgs ys
  | .reuse y _ _ ys | .ap y ys => y == x || inArgs ys
  | .reset _ y | .proj _ y | .uproj _ y | .sproj _ _ y | .box _ y | .unbox y | .isShared y => y == x
  | .lit _ => false
where
  inArgs (ys : Array Arg) : Bool := ys.any (· == .var x)

/-- Whether a body mentions the variable `x`. IR variables are never rebound, so
there is no shadowing to consider. -/
partial def mentions (x : VarId) : FnBody → Bool
  | .vdecl _ _ e b => usedIn x e || mentions x b
  | .jdecl _ _ v b => mentions x v || mentions x b
  | .set y _ z b => y == x || z == .var x || mentions x b
  | .uset y _ z b | .sset y _ _ z _ b => y == x || z == x || mentions x b
  | .setTag y _ b | .inc y _ _ _ b | .dec y _ _ _ b | .del y b => y == x || mentions x b
  | .case _ y _ alts => y == x || alts.any (mentions x ·.body)
  | .ret y => y == .var x
  | .jmp _ ys => ys.any (· == .var x)
  | .unreachable => false

/-- What the translation of a body needs to know. -/
structure Scope where
  ids : Name → Option FnId
  /-- The IR variable behind each binding, most recent first. `none` is the erased value. -/
  vars : List (Option Index)
  /-- The join points in scope, most recent first. -/
  joins : List (Index × FnBody) := []

def Scope.push (s : Scope) (x : VarId) : Scope := { s with vars := some x.idx :: s.vars }

def Scope.var (s : Scope) (x : VarId) : Except Reason Var :=
  match s.vars.idxOf? (some x.idx) with
  | some i => .ok i
  | none => .error s!"unbound variable x_{x.idx}"

def Scope.arg (s : Scope) : Arg → Except Reason Var
  | .var x => s.var x
  | .erased =>
    match s.vars.idxOf? none with
    | some i => .ok i
    | none => .error "no erased value in scope"

def Scope.args (s : Scope) (xs : Array Arg) : Except Reason (List Var) := xs.toList.mapM s.arg

def Scope.fn (s : Scope) (f : Name) : Except Reason FnId :=
  match s.ids (target f) with
  | some i => .ok i
  | none => .error s!"unknown function {f}"

def ctor (s : Scope) (ty : IRType) (i : CtorInfo) (ys : Array Arg) : Except Reason Core.Expr := do
  if i.usize > 0 || i.ssize > 0 then throw s!"scalar fields of {i.name}"
  match intTy? ty with
  | some ty => return .uint ty i.cidx
  | none => return .ctor i.cidx (← s.args ys)

def expr (s : Scope) (ty : IRType) : Expr → Except Reason Core.Expr
  | .ctor i ys => ctor s ty i ys
  | .reset .. => return .erased
  | .reuse _ i _ ys => ctor s ty i ys
  | .proj i x => return .proj i (← s.var x)
  | .uproj .. | .sproj .. => throw "scalar field access"
  | .fap f ys => return .fap (← s.fn f) (← s.args ys)
  | .pap f ys => return .pap (← s.fn f) (← s.args ys)
  | .ap f ys => return .ap (← s.var f) (← s.args ys)
  | .box ty x =>
    match intTy? ty with
    | some ty => return .unbox ty (← s.var x)
    | none => throw "boxing a float"
  | .unbox x =>
    match intTy? ty with
    | some ty => return .unbox ty (← s.var x)
    | none => throw "unboxing a float"
  | .lit (.num n) =>
    match ty, intTy? ty with
    | _, some ty => return .uint ty n
    | .float, _ | .float32, _ => throw "float literal"
    | _, none => return .lit n
  | .lit (.str s) => return .str s
  | .isShared _ => return .uint .u8 1

/-- An update in place is translated by giving the name `x` to an updated copy. A
join point declared earlier would still see the old value, so it must not mention `x`. -/
def checkUpdate (s : Scope) (x : VarId) : Except Reason Unit :=
  if s.joins.any fun (_, b) => mentions x b then
    throw s!"join point uses x_{x.idx}, which is updated in place"
  else return

partial def body (s : Scope) : FnBody → Except Reason Body
  | .vdecl x ty e b => return .bind (← expr s ty e) (← body (s.push x) b)
  | .jdecl j xs v b => do
    let inner := xs.foldl (fun s x => s.push x.x) s
    return .join xs.size (← body inner v) (← body { s with joins := (j.idx, v) :: s.joins } b)
  | .set x i y b => do
    checkUpdate s x
    return .bind (.setField (← s.var x) i (← s.arg y)) (← body (s.push x) b)
  | .setTag x tag b => do
    checkUpdate s x
    return .bind (.setTag (← s.var x) tag) (← body (s.push x) b)
  | .uset .. | .sset .. => throw "scalar field update"
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => body s b
  | .case _ x _ alts => do
    let x ← s.var x
    let mut branches := []
    let mut dflt := none
    for alt in alts do
      match alt with
      | .ctor i b => branches := branches ++ [(i.cidx, ← body s b)]
      | .default b => dflt := some (← body s b)
    return .case x branches dflt
  | .ret x => return .ret (← s.arg x)
  | .jmp j ys =>
    match s.joins.findIdx? (·.1 == j.idx) with
    | some i => return .jmp i (← s.args ys)
    | none => throw s!"unknown join point block_{j.idx}"
  | .unreachable => return .unreachable

/-- Translate one declaration, with the reason if it is not supported. -/
def decl (ids : Name → Option FnId) (d : Decl) : Fn × Option Reason :=
  let arity := d.params.size
  let missing (why : Reason) : Fn × Option Reason :=
    let name := s!"{d.name}: {why}"
    (⟨arity, .missing name⟩, some name)
  match d with
  | .extern (xs := xs) (ext := ext) .. =>
    match Lean.getExternEntryFor ext `c with
    | some (.standard _ f) =>
      match prims.lookup f with
      | some p =>
        -- The C function is not given the erased arguments. The last argument is variable `0`.
        let used := (List.range arity).filter fun i =>
          match xs[i]?.map (·.ty) with
          | some .erased | some .void => false
          | _ => true
        (⟨arity, .bind (.prim p (used.map (arity - 1 - ·))) (.ret 0)⟩, none)
      | none => missing f
    | _ => missing "extern without a C function"
  -- Lean uses this body for declarations implemented some other way.
  | .fdecl (body := .unreachable) .. => missing "no compiled body"
  | .fdecl (xs := xs) (body := b) .. =>
    let s : Scope := { ids, vars := none :: xs.toList.reverse.map (some ·.x.idx) }
    match body s b with
    | .ok b => (⟨arity, .bind .erased b⟩, none)
    | .error why => missing why

structure Result where
  /-- Function `0` is the root. -/
  program : Program
  names : Array Name
  /-- What was left out. Reaching any of these traps. -/
  missing : List Reason

/-- Translate `root` and everything it can call. -/
partial def translate (env : Environment) (root : Name) : Except Reason Result := do
  let rec collect (seen : Array (Name × Option Decl)) : List Name → Array (Name × Option Decl)
    | [] => seen
    | n :: ns =>
      if seen.any (·.1 == n) then collect seen ns
      else
        let d := findEnvDecl env n
        let next := match d with
          | some (.fdecl (body := b) ..) => callees b
          | _ => []
        collect (seen.push (n, d)) (ns ++ next)
  let decls := collect #[] [root]
  let some (_, some _) := decls[0]? | throw s!"no IR for {root}"
  let ids := fun n => decls.findIdx? (·.1 == n)
  let out := decls.map fun
    | (_, some d) => decl ids d
    | (n, none) => (⟨0, .missing s!"{n}: no IR"⟩, some s!"{n}: no IR")
  return { program := out.toList.map (·.1), names := decls.map (·.1),
           missing := out.toList.filterMap (·.2) }

end LeanMachine.FromIR
