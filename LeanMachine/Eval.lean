import Lean
import LeanMachine.Files
import LeanMachine.Support

/-!
# Running code that was compiled in the same run

Lean evaluates a file's own macros, tactics and notation while it compiles the rest of the
file. This is an interpreter for the compiled form of that code. It is an ordinary program
of the machine, so what it runs can do no more than any other program can.

Functions of imported modules that are part of the program are called directly. The run
gets a table of them as input.
-/

namespace LeanMachine.Eval

open Lean Lean.IR

/-- A function of the program. One without parameters is given as a function of the unit value. -/
structure Builtin where
  name : Name
  arity : Nat
  fn : Obj

/-- By hash, so that `h` is in the bucket `h % size`. -/
initialize builtinsRef : IO.Ref (Array (Array Builtin)) ← IO.mkRef #[]
/-- The values that initializers of imported modules defined. -/
initialize globalsRef : IO.Ref (Std.HashMap Name Obj) ← IO.mkRef {}

@[extern "lean_machine_ctor"]
opaque mkCtor (tag : Nat) (fields : Array Obj) (scalars : Nat) : BaseIO Obj
@[extern "lean_machine_tag"]
opaque tagOf (x : @& Obj) : Nat
@[extern "lean_machine_field"]
opaque field (x : @& Obj) (i : Nat) : Obj
@[extern "lean_machine_set_field"]
opaque setField (x : Obj) (i : Nat) (y : Obj) : Obj
@[extern "lean_machine_set_tag"]
opaque setTag (x : Obj) (tag : Nat) : Obj
@[extern "lean_machine_scalar"]
opaque scalar (x : @& Obj) (kind word offset : Nat) : Obj
@[extern "lean_machine_set_scalar"]
opaque setScalar (x : Obj) (kind word offset : Nat) (y : Obj) : Obj
/-- There is no such operation, so this ends the run. -/
@[extern "lean_machine_stop"]
opaque stop (_ : Unit) : BaseIO Obj

@[noinline] def fail (message : String) : BaseIO Obj := do
  Support.output s!"interpreter: {message}\n"
  stop ()

@[extern "lean_ir_find_env_decl"]
opaque findDecl (env : Environment) (n : Name) : Option Decl

inductive Sym where
  | const (f : Obj)
  | fn (arity : Nat) (f : Obj)
  | decl (d : Decl)

unsafe instance : Inhabited Obj := ⟨unsafeCast ()⟩

/-- The numbers of `Prim.scalarKind?`. -/
def kindOf : IRType → Nat
  | .uint8 => 0 | .uint16 => 1 | .uint32 => 2 | .uint64 => 3 | .usize => 4
  | .float => 5 | .float32 => 6 | _ => 7

unsafe def ofNat (ty : IRType) (n : Nat) : Obj :=
  match ty with
  | .uint8 => unsafeCast (UInt8.ofNat n)
  | .uint16 => unsafeCast (UInt16.ofNat n)
  | .uint32 => unsafeCast (UInt32.ofNat n)
  | .uint64 => unsafeCast (UInt64.ofNat n)
  | .usize => unsafeCast (USize.ofNat n)
  | .float => unsafeCast (Float.ofNat n)
  | .float32 => unsafeCast (Float32.ofNat n)
  | _ => unsafeCast n

/-! Calls are actions, so that the compiler keeps their order. -/

@[noinline] unsafe def apply1 (f a : Obj) : BaseIO Obj :=
  return (unsafeCast f : Obj → Obj) a
@[noinline] unsafe def apply2 (f a b : Obj) : BaseIO Obj :=
  return (unsafeCast f : Obj → Obj → Obj) a b
@[noinline] unsafe def apply3 (f a b c : Obj) : BaseIO Obj :=
  return (unsafeCast f : Obj → Obj → Obj → Obj) a b c
@[noinline] unsafe def apply4 (f a b c d : Obj) : BaseIO Obj :=
  return (unsafeCast f : Obj → Obj → Obj → Obj → Obj) a b c d

unsafe def apply (f : Obj) (xs : Array Obj) (i : Nat := 0) : BaseIO Obj :=
  match xs.size - i with
  | 0 => return f
  | 1 => apply1 f xs[i]!
  | 2 => apply2 f xs[i]! xs[i + 1]!
  | 3 => apply3 f xs[i]! xs[i + 1]! xs[i + 2]!
  | 4 => apply4 f xs[i]! xs[i + 1]! xs[i + 2]! xs[i + 3]!
  | _ => do
    let g ← apply4 f xs[i]! xs[i + 1]! xs[i + 2]! xs[i + 3]!
    apply g xs (i + 4)

/-- A function of `n` more arguments that gives all of them to `g`. -/
unsafe def curry (g : Array Obj → BaseIO Obj) (xs : Array Obj) : Nat → Obj
  | 0 => unsafeBaseIO (g xs)
  | n + 1 => unsafeCast fun (x : Obj) => curry g (xs.push x) n

/-- What the interpreter needs to know, and what it has already found out. -/
structure Ctx where
  env : Environment
  syms : IO.Ref (Std.HashMap Name Sym)
  consts : IO.Ref (Std.HashMap Name Obj)

def target : Name → Name
  | .str n "_boxed" => n
  | n => n

def findBuiltin (n : Name) : BaseIO (Option Builtin) := do
  let table ← builtinsRef.get
  if table.isEmpty then return none
  return (table[n.hash.toNat % table.size]?).bind (·.find? (·.name == n))

def find? (cx : Ctx) (n : Name) : BaseIO (Option Sym) := do
  if let some s := (← cx.syms.get)[n]? then return some s
  let s ← match ← findBuiltin n with
    | some b => pure (some (if b.arity = 0 then .const b.fn else .fn b.arity b.fn))
    | none => pure ((findDecl cx.env n).map .decl)
  if let some s := s then cx.syms.modify (·.insert n s)
  return s

unsafe def put (env : Array Obj) (x : Nat) (v : Obj) : Array Obj :=
  if x < env.size then env.set! x v else put (env.push (unsafeCast ())) x v

unsafe def arg (env : Array Obj) : Arg → Obj
  | .var x => env[x.idx]!
  | .erased => unsafeCast ()

abbrev Joins := List (Nat × Array Param × FnBody)

mutual

unsafe def run (cx : Ctx) (env : Array Obj) (joins : Joins) (b : FnBody) : BaseIO Obj := do
  match b with
  | .vdecl x ty e b => do
    -- The last call of a function takes no stack.
    if let .fap f ys := e then
      if let .ret (.var y) := b then
        if x.idx == y.idx then return ← callOrLoad cx f (ys.map (arg env))
    let v ← eval cx env ty e
    run cx (put env x.idx v) joins b
  | .jdecl j xs v b => run cx env ((j.idx, xs, v) :: joins) b
  | .set x i y b => update env x b fun o => setField o i (arg env y)
  | .setTag x tag b => update env x b fun o => setTag o tag
  | .uset x n y b => update env x b fun o => setScalar o 4 n 0 env[y.idx]!
  | .sset x n o y ty b => update env x b fun r => setScalar r (kindOf ty) n o env[y.idx]!
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => run cx env joins b
  | .case _ x _ alts => do
    let tag := tagOf env[x.idx]!
    let found := alts.find? fun
      | .ctor info _ => info.cidx == tag
      | .default _ => true
    match found with
    | some (.ctor _ b) | some (.default b) => run cx env joins b
    | none => fail "no alternative"
  | .ret x => return arg env x
  | .jmp j ys => do
    let vs := ys.map (arg env)
    match joins.lookup j.idx with
    | some (xs, b) =>
      let mut env := env
      for x in xs, v in vs do env := put env x.x.idx v
      run cx env joins b
    | none => fail "unknown join point"
  | .unreachable => fail "reached code that should not be reachable"
where
  update (env : Array Obj) (x : VarId) (b : FnBody) (f : Obj → Obj) : BaseIO Obj :=
    run cx (env.set! x.idx (f env[x.idx]!)) joins b

unsafe def eval (cx : Ctx) (env : Array Obj) (ty : IRType) (e : IR.Expr) : BaseIO Obj := do
  match e with
  | .ctor i ys | .reuse _ i _ ys =>
    if kindOf ty < 5 then return ofNat ty i.cidx
    mkCtor i.cidx (ys.map (arg env)) (8 * i.usize + i.ssize)
  | .reset .. => return unsafeCast ()
  | .proj i x => return field env[x.idx]! i
  | .uproj n x => return scalar env[x.idx]! 4 n 0
  | .sproj n o x => return scalar env[x.idx]! (kindOf ty) n o
  | .fap f ys => callOrLoad cx f (ys.map (arg env))
  | .pap f ys => do
    let g ← function cx f
    apply g (ys.map (arg env))
  | .ap f ys => apply env[f.idx]! (ys.map (arg env))
  -- The machine's values say what they are, so both forms are the same.
  | .box _ x | .unbox x => return env[x.idx]!
  | .lit (.num n) => return ofNat ty n
  | .lit (.str s) => return unsafeCast s
  | .isShared _ => return unsafeCast (1 : UInt8)

unsafe def callOrLoad (cx : Ctx) (f : Name) (xs : Array Obj) : BaseIO Obj :=
  if xs.isEmpty then load cx f
  else do
    match ← find? cx (target f) with
    | some (.fn _ g) => apply g xs
    | some (.decl d) => enter cx d xs
    | some (.const _) => fail s!"'{f}' is not a function"
    | none => fail s!"unknown declaration '{f}'"

unsafe def enter (cx : Ctx) (d : Decl) (xs : Array Obj) : BaseIO Obj := do
  match d with
  | .fdecl _ ps _ b info =>
    let mut env := Array.replicate (info.maxVar + 1) (unsafeCast ())
    for p in ps, x in xs do env := put env p.x.idx x
    run cx env [] b
  | .extern f .. => fail s!"could not find an implementation of the external declaration '{f}'"

/-- The value of a declaration without parameters, computed once. -/
unsafe def load (cx : Ctx) (f : Name) : BaseIO Obj := do
  if let some v := (← cx.consts.get)[f]? then return v
  if let some v := (← globalsRef.get)[f]? then return v
  match ← find? cx f with
  | some (.const g) => apply1 g (unsafeCast ())
  | some (.fn ..) => fail s!"'{f}' is not a constant"
  | some (.decl d) => do
    let v ← enter cx d #[]
    cx.consts.modify (·.insert f v)
    return v
  | none => fail s!"unknown declaration '{f}'"

unsafe def function (cx : Ctx) (f : Name) : BaseIO Obj := do
  let f := target f
  match ← find? cx f with
  | some (.fn _ g) => return g
  | some (.decl d) => return curry (fun xs => enter cx d xs) #[] d.params.size
  | some (.const _) => fail s!"'{f}' is not a function"
  | none => fail s!"unknown declaration '{f}'"

end

/-- The last context, which most evaluations can use again. -/
initialize lastRef : IO.Ref (Option Ctx) ← IO.mkRef none

unsafe def context (env : Environment) : BaseIO Ctx := do
  if let some cx ← lastRef.get then
    if ptrEq cx.env env then return cx
  let cx := { env, syms := ← IO.mkRef {}, consts := ← IO.mkRef {} }
  lastRef.set (some cx)
  return cx

unsafe def evalConstIO (env : Environment) (n : Name) : BaseIO (Except String Obj) := do
  if let some bad := getSorryDep env n then
    return .error s!"cannot evaluate code because '{bad}' uses 'sorry' and/or contains errors"
  let cx ← context env
  match ← find? cx n with
  | none => return .error s!"(interpreter) unknown declaration '{n}'"
  | some (.const _) => return .ok (← load cx n)
  | some (.fn _ f) => return .ok f
  | some (.decl d) =>
    if regularInitAttr.getParam? env n matches some (.str ..) then
      unless (← globalsRef.get).contains n do
        return .error s!"cannot evaluate `[init]` declaration '{n}' in the same module"
    if d.params.isEmpty then return .ok (← load cx n) else return .ok (← function cx n)

/-- Stands in for `Lean.Environment.evalConst`. -/
unsafe def evalConst (env : @& Environment) (_ : @& Options) (n : @& Name) : Except String Obj :=
  unsafeBaseIO (evalConstIO env n)

/-- Run the initializer of an imported module, and keep the value that it gives `decl`. -/
unsafe def runInit (env : @& Environment) (_ : @& Options) (decl init : @& Name) : IO Unit := do
  let action ← IO.ofExcept (← evalConstIO env init)
  let v ← (unsafeCast action : IO Obj)
  globalsRef.modify (·.insert decl v)

/-- Whether the module is part of the program, which has run its initializers already. -/
def modInit (symbol : @& String) : IO Bool :=
  return match (symbol.splitOn "initialize_").getLast? with
    | some s => ["Init", "Std", "Lean"].any fun r => s == r || s.startsWith (r ++ "_")
    | none => false

end LeanMachine.Eval
