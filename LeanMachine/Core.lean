import Std.Data.HashSet
import Std.Data.HashMap
import LeanMachine.Prim
import LeanMachine.Functions

/-!
# The core instruction set

A small language with closures, constructors, references and cooperative threads
(spec sections 2, 3 and 5), given as a task language for the concurrent layer.

Every operand is checked: anything that does not fit is a `CoreTrap`, never an
assumption.
-/

namespace LeanMachine.Core

/-- A use of a binding. Bindings are numbered from the outermost, so the first
argument of a function is `0`. `move` marks the last use: it leaves `erased`
behind, so that the machine holds no copy of a value that is about to be updated. -/
structure Var where
  i : Nat
  move : Bool := false
  deriving Repr, BEq, Inhabited

instance : OfNat Var n := ⟨{ i := n }⟩

/-- Operations on a task's own state. -/
inductive Sys where
  | mkRef | getRef | setRef
  /-- Read a reference and leave `erased` in it, until it is set again. -/
  | takeRef
  | swapRef
  /-- Suspend a closure, to be applied to the unit value when first needed. -/
  | mkThunk
  | thunkPure
  /-- A number that identifies an object, standing in for its address. -/
  | addr
  /-- A Lean task that applies a closure to the unit value. -/
  | threadSpawn
  | threadPure
  /-- Given a function and a task, a task that applies the function to its result. -/
  | threadMap
  /-- The same for a function that returns a task, which is waited for in turn. -/
  | threadBind
  /-- The same two for functions that are `IO` actions, which take one more argument. -/
  | threadMapIO | threadBindIO
  /-- Whether a task has finished: 2 if so, else 0. -/
  | threadState
  /-- Make a promise: an object that refers to a cell. Its result is the cell itself, so
  that holding the result is not the same as being able to resolve the promise. -/
  | newCell
  /-- Resolve a promise with `some` of a value. Later resolutions are ignored, as in Lean. -/
  | resolveCell
  /-- Write a message. -/
  | output
  /-- Given a number `k`, a position and bytes, write the bytes at that position of output
  file `k`. The host opens the files before the run; the program can only name them. -/
  | writeFile
  /-- Report a panic: given the default value and the message, continue with the default. -/
  | panic
  | initializing
  | endInit
  /-- Make a constructor, given its tag, an array of fields and the number of scalar bytes. -/
  | mkCtor
  /-- Ask the host for a file, given its path. The answer is bytes: 0 for none, 1 for a
  directory, or 2 followed by the file's bytes. Here the answers are part of the input, as the host
  gave them in a run that it recorded; a path not among them has none. -/
  | askFile
  /-- Given a set of modules, as bits, and a name, `some` of the program's function of that name
  (`Functions.lean`), as the name, its number of arguments and a closure of it, if one of the
  modules has it. -/
  | findFunction
  /-- Lean's `Expr.instantiate`: given a term, an array to substitute and whether from its last,
  `some` of the result, or `none` where the machine leaves it to `instantiateCore`. -/
  | instantiate
  /-- For `instantiateLevelParams`: given a term, `some` of an array of the constants and sorts in
  it with level parameters, once for each with each number of binders crossed, or `none`. -/
  | leaves
  /-- Given a term and an array, `some` of the term with what `leaves` gives replaced by the
  array's elements, in order, or `none`. -/
  | replaceLeaves
  /-- Given a `u64` and a name, `some` of what `cacheAdd` added for them first, compared as
  data, or `none`. One table for the whole run: a program keeps there what it would compute
  again otherwise, such as Lean's lookups of imported constants. -/
  | cacheFind
  /-- Given a `u64`, a name and a value, add it to the table. -/
  | cacheAdd
  deriving Repr, BEq

inductive Expr where
  /-- A constant that takes no computation. -/
  | lit (v : Val)
  | ctor (tag : Nat) (xs : Array Var) (scalars : Nat := 0)
  | proj (i : Nat) (x : Var)
  /-- Read a scalar field: a fixed-width value, `offset` bytes after word `word`. Words
  are counted from the start of the constructor, so the first follow its ordinary fields. -/
  | getScalar (ty : IntTy) (word offset : Nat) (x : Var)
  | getFloat (word offset : Nat) (x : Var)
  | prim (p : Prim) (xs : Array Var)
  /-- Read an array element, with a default for an index out of range. -/
  | arrGetD (d xs i : Var)
  /-- Read a value of the given fixed-width type, in whatever form it has. -/
  | unbox (ty : IntTy) (x : Var)
  /-- Full application: the argument count must match. -/
  | fap (f : FnId) (xs : Array Var)
  /-- Make a closure. -/
  | pap (f : FnId) (xs : Array Var)
  /-- Apply a closure. -/
  | ap (x : Var) (ys : Array Var)
  /-- The value of a function without parameters, computed once per task. -/
  | const (f : FnId)
  /-- Give such a function its value. -/
  | setConst (f : FnId) (x : Var)
  | sys (op : Sys) (xs : Array Var)
  /-- The value of a thunk, computing it if need be. -/
  | force (x : Var)
  /-- Wait for a Lean task or promise, letting other threads of this task run. -/
  | wait (x : Var)
  /-- Which of Lean's threads is running, as a `u64`: 0 for the main one. -/
  | thread
  /-- Start a machine task that applies a closure to the unit value. -/
  | spawn (x : Var)
  | newPromise
  | resolve (p x : Var)
  /-- Wait for a machine task or promise. -/
  | await (x : Var)
  /-- The result of applying a closure to the unit value, computed at most once in
  the whole run. The closure must be plain data: it is the memo key. -/
  | memo (x : Var)
  deriving Repr

inductive Body where
  | ret (x : Var)
  | bind (e : Expr) (b : Body)
  /-- Forget a value that is not used again. -/
  | drop (x : Nat) (b : Body)
  /-- Replace field `i` of the constructor bound to `x`. Only this binding changes. -/
  | setField (x : Nat) (i : Nat) (y : Var) (b : Body)
  | setScalar (x : Nat) (word offset width : Nat) (y : Var) (b : Body)
  | setTag (x : Nat) (tag : Nat) (b : Body)
  /-- Declare a join point of `arity` parameters, with body `jp`, for use in `b`. -/
  | join (arity : Nat) (jp b : Body)
  /-- Continue at a join point: `0` is the most recent. -/
  | jmp (j : Nat) (ys : Array Var)
  /-- Branch on a constructor tag or fixed-width value: the first alternative with that tag, else the default. -/
  | case (x : Nat) (alts : List (Nat × Body)) (default : Option Body)
  | unreachable
  /-- Something the machine does not support, by name. -/
  | missing (name : String)
  deriving Repr, Inhabited

structure Fn where
  arity : Nat
  body : Body
  deriving Repr, Inhabited

abbrev Program := Array Fn

/-- A join point in scope: how many bindings there were where it was declared. -/
structure JoinPoint where
  depth : Nat
  arity : Nat
  body : Body
  deriving Repr, Inhabited

inductive Frame where
  /-- Bind the returned value and continue. -/
  | bind (env : Array Val) (joins : List JoinPoint) (b : Body)
  /-- Apply the returned closure to leftover arguments. -/
  | app (args : Array Val)
  /-- Apply a closure to the returned value. -/
  | applyTo (f : Val)
  /-- Keep the returned value as that of constant `f`. -/
  | const (f : FnId)
  /-- Keep the returned value as that of thunk `i`. -/
  | thunk (i : Nat)
  /-- Wait for the returned Lean task. -/
  | wait
  /-- The end of a thread: the returned value is the result of cell `i`. -/
  | finish (i : Nat)
  deriving Repr, Inhabited

inductive Control where
  | run (env : Array Val) (joins : List JoinPoint) (b : Body)
  | ret (v : Val)
  | apply (f : Val) (args : Array Val)
  deriving Repr, Inhabited

inductive Cell where
  | done (v : Val)
  /-- Waiting, with the threads to continue when there is a value, latest first. -/
  | pending (waiters : List (List Frame))
  deriving Repr, Inhabited

inductive Thunk where
  | done (v : Val)
  | suspended (f : Val)
  deriving Repr, Inhabited

/-- The state of a machine task. Other tasks may hold values that name a reference,
thunk or cell, but have no way to reach its contents. -/
structure Heap where
  refs : Array Val := #[]
  thunks : Array Thunk := #[]
  cells : Array Cell := #[]
  consts : Array (Option Val) := #[]
  /-- Threads that can run, as a queue: take from `ready`, then from `later` reversed. -/
  ready : List (Val × List Frame) := []
  later : List (Val × List Frame) := []
  /-- The result of the task itself, kept while its other threads finish. -/
  result : Option Val := none
  output : Array String := #[]
  /-- How many files the program can write. -/
  files : Nat := 0
  /-- Writes to them that the host has yet to carry out: file, position and bytes. -/
  writes : Array (Nat × Nat × ByteArray) := #[]
  /-- What the host answers when asked for a file, by path, as `askFile` gives it. -/
  answers : Array (String × ByteArray) := #[]
  initialized : Bool := false
  /-- The last allocation number in the input, which is plain data. -/
  inputIds : Nat := 0
  /-- The program's table of functions by name (`Functions.lean`). -/
  functions : ByteArray := .empty
  /-- How many children this task has started. -/
  kids : Nat := 0
  /-- How many promises this task has created. -/
  proms : Nat := 0
  /-- The table of `cacheAdd`, in the order of adding. -/
  cache : Array (Nat × Val × Val) := #[]
  deriving Repr, Inhabited

structure Cfg where
  control : Control
  stack : List Frame := []
  /-- The last allocation number used. -/
  ids : Nat := 0
  heap : Heap := {}
  deriving Repr, Inhabited

abbrev Act := Action Cfg Val CoreTrap Data

/-! ## Reading variables -/

@[inline] def read (env : Array Val) (x : Var) (k : Val → Act) : Act :=
  if h : x.i < env.size then k env[x.i] else .trap .unboundVar

/-- The bindings after a use of `x`. -/
@[inline] def after (env : Array Val) (x : Var) : Array Val :=
  if x.move then env.setIfInBounds x.i .erased else env

def readAll (env : Array Val) (xs : Array Var) : Option (Array Val) :=
  xs.mapM fun x => env[x.i]?

@[inline] def afterAll (env : Array Val) (xs : Array Var) : Array Val :=
  xs.foldl after env

@[inline] def check (r : Except CoreTrap α) (k : α → Act) : Act :=
  match r with
  | .ok a => k a
  | .error e => .trap e

/-! ## Calls -/

/-- Enter `f` with exactly the arguments it expects. -/
@[inline] def enter (prog : Program) (f : FnId) (args : Array Val) (stack : List Frame)
    (ids : Nat) (heap : Heap) : Act :=
  if h : f < prog.size then
    if args.size = prog[f].arity then
      .local { control := .run args [] prog[f].body, stack, ids, heap }
    else .trap .arityMismatch
  else .trap .unknownFn

/-- Apply `f` to `args`; calls only once there are enough arguments. -/
def applyClosure (prog : Program) (f : Val) (args : Array Val) (stack : List Frame)
    (ids : Nat) (heap : Heap) : Act :=
  match f with
  | .clo fn held =>
    if h : fn < prog.size then
      let arity := prog[fn].arity
      let all := held ++ args
      if all.size < arity then .local { control := .ret (.clo fn all), stack, ids, heap }
      else if all.size = arity then
        .local { control := .run all [] prog[fn].body, stack, ids, heap }
      else
        .local { control := .run (all.extract 0 arity) [] prog[fn].body,
                 stack := .app (all.extract arity all.size) :: stack, ids, heap }
    else .trap .unknownFn
  | _ => .trap .notClosure

/-- The stack for a call whose result is bound in `b`. A call in tail position adds no frame. -/
@[inline] def pushBind (env : Array Val) (joins : List JoinPoint) (b : Body)
    (stack : List Frame) : List Frame :=
  match b with
  | .ret x => if x.i = env.size then stack else .bind env joins b :: stack
  | _ => .bind env joins b :: stack

/-! ## The task's own state -/

/-- The index of a reference, thunk or cell, if this task owns it. -/
@[inline] def owned (t : TaskId) (v : Val) : Except CoreTrap Nat :=
  match v with
  | .ref o i | .thunk o i | .cell o i => if o = t then .ok i else .error .foreignRef
  | _ => .error .notRef

namespace Heap

/-- Let a thread continue with `v` once the current one stops. -/
@[inline] def wake (h : Heap) (v : Val) (k : List Frame) : Heap :=
  { h with later := (v, k) :: h.later }

/-- Continue thread `k` with the value of cell `i`, now or when there is one. -/
def onCell (h : Heap) (i : Nat) (k : List Frame) : Except CoreTrap Heap :=
  match h.cells[i]? with
  | some (.done v) => .ok (h.wake v k)
  | some (.pending ws) => .ok { h with cells := h.cells.setIfInBounds i (.pending (k :: ws)) }
  | none => .error .danglingRef

/-- Give cell `i` its value. -/
def finish (h : Heap) (i : Nat) (v : Val) : Except CoreTrap Heap :=
  match h.cells[i]? with
  | some (.pending ws) =>
    let h := { h with cells := h.cells.setIfInBounds i (.done v) }
    .ok (ws.foldr (fun k h => h.wake v k) h)
  | some (.done _) => .ok h
  | none => .error .danglingRef

@[inline] def newCell (h : Heap) (c : Cell) : Nat × Heap :=
  (h.cells.size, { h with cells := h.cells.push c })

end Heap

/-- A distinct number for each address, with well-mixed low bits: addresses are multiples of
a power of two, which a hash table handles badly. -/
@[inline] unsafe def addressKey (v : Val) : UInt64 :=
  let k := (ptrAddrUnsafe v).toUInt64 * 0x9E3779B97F4A7C15
  k ^^^ (k >>> 32)

/-- Follow the values in `todo`. Each object is visited once. The state is passed as
separate arguments so that it is updated in place. -/
unsafe def Heap.reach (h : Heap) (found refs thunks cells : Std.HashSet Nat)
    (seen : Std.HashSet UInt64) (todo : Array Val) : Std.HashSet Nat :=
  if hn : todo.size = 0 then found
  else
    let v := todo[todo.size - 1]
    let todo := todo.pop
    match v with
    | .ctor tag fs _ id =>
      if fs.isEmpty || (id != 0 && id ≤ h.inputIds) then reach h found refs thunks cells seen todo
      else
        let (old, seen) := seen.containsThenInsert (addressKey v)
        if old then reach h found refs thunks cells seen todo
        else if tag == promiseTag then
          match fs with
          | #[.cell _ i] => reach h (found.insert i) refs thunks cells seen todo
          | _ => reach h found refs thunks cells seen todo
        else reach h found refs thunks cells seen (todo ++ fs)
    | .clo _ xs | .array xs =>
      if xs.isEmpty then reach h found refs thunks cells seen todo
      else
        let (old, seen) := seen.containsThenInsert (addressKey v)
        if old then reach h found refs thunks cells seen todo
        else reach h found refs thunks cells seen (todo ++ xs)
    | .ref _ i =>
      let (old, refs) := refs.containsThenInsert i
      if old then reach h found refs thunks cells seen todo
      else reach h found refs thunks cells seen (todo.push (h.refs[i]?.getD .erased))
    | .thunk _ i =>
      let (old, thunks) := thunks.containsThenInsert i
      if old then reach h found refs thunks cells seen todo
      else match h.thunks[i]? with
        | some (.done v) | some (.suspended v) =>
          reach h found refs thunks cells seen (todo.push v)
        | none => reach h found refs thunks cells seen todo
    | .cell _ i =>
      let (old, cells) := cells.containsThenInsert i
      if old then reach h found refs thunks cells seen todo
      else match h.cells[i]? with
        | some (.done v) => reach h found refs thunks cells seen (todo.push v)
        | _ => reach h found refs thunks cells seen todo
    | _ => reach h found refs thunks cells seen todo

/-- What can be reached from the waiting threads and the constants: the cells of promises
that could still be resolved, and the cells that threads will fill in. This looks at
addresses to visit nothing twice; the answer does not depend on them. -/
unsafe def Heap.awaitedUnsafe (h : Heap) : Std.HashSet Nat :=
  let (found, todo) := h.cells.foldl (init := (({} : Std.HashSet Nat), h.consts.filterMap id)) fun s c =>
    match c with
    | .pending ws => ws.foldl (init := s) fun s stack => stack.foldl (init := s) fun (found, todo) frame =>
      match frame with
      | .bind env _ _ => (found, todo ++ env)
      | .app args => (found, todo ++ args)
      | .applyTo f => (found, todo.push f)
      | .finish i => (found.insert i, todo)
      | .const _ | .thunk _ | .wait => (found, todo)
    | .done _ => s
  h.reach found {} {} {} {} todo

@[implemented_by Heap.awaitedUnsafe]
opaque Heap.awaited (h : Heap) : Std.HashSet Nat

/-- Nothing can run. As in Lean, a promise that can no longer be resolved, because nothing
refers to it, has the result `none`. Gives that to all threads waiting for such a promise. -/
def Heap.dropPromises (h : Heap) : Heap := Id.run do
  let awaited := h.awaited
  let mut out := h
  for c in h.cells, i in [0:h.cells.size] do
    if let .pending (_ :: _) := c then
      unless awaited.contains i do
        if let .ok h := out.finish i (.ctor 0 #[]) then out := h
  return out

/-- Run the next thread that can, or end the task. -/
def dispatch (ids : Nat) (h : Heap) : Act :=
  match h.ready with
  | (v, stack) :: ready => .local { control := .ret v, stack, ids, heap := { h with ready } }
  | [] =>
    match h.later.reverse with
    | (v, stack) :: ready =>
      .local { control := .ret v, stack, ids, heap := { h with ready, later := [] } }
    | [] =>
      match h.result with
      | some v => .finish v
      | none =>
        let h := h.dropPromises
        match h.later.reverse with
        | (v, stack) :: ready =>
          .local { control := .ret v, stack, ids, heap := { h with ready, later := [] } }
        | [] => .trap .deadlock

/-- What `ptrAddrUnsafe` gives. Here an object's address is eight times its allocation number,
a value that Lean represents as a tagged word gets an odd number, and anything else gets a new
number each time, so it is never found equal to anything. This is one choice of many: as with
Lean, where it is the address in memory, the address of an object only has to stay the same
while the object lives and differ from that of every other object alive, and a tagged word's
is odd. The Rust implementations give the address in memory, so their runs can differ from this
one, and from each other, wherever a program depends on the addresses, as in Lean. Lean's own
code only uses them to find work already done, which changes how many steps a run takes, but
not its results. -/
def addrOf (v : Val) (ids : Nat) : Val × Nat :=
  let fresh := (Val.uint .usize (8 * .ofNat (ids + 1)), ids + 1)
  match v with
  | .ctor tag fs _ id =>
    if id ≠ 0 then (.uint .usize (8 * .ofNat id), ids)
    else if fs.isEmpty then (.uint .usize (2 * .ofNat tag + 1), ids)
    else fresh
  | .nat n => if n < 2 ^ 63 then (.uint .usize (2 * .ofNat n + 1), ids) else fresh
  | .uint _ n => if n < 2 ^ 63 then (.uint .usize (2 * n + 1), ids) else fresh
  | .erased => (.uint .usize 1, ids)
  | _ => fresh

/-! ## The operation `instantiate`

Lean's `Expr.instantiate`, as `LeanMachine.Support.instantiateCore` does it: the same traversal,
the same cache, the same results. A term is told apart by its allocation number, as
`ptrAddrUnsafe` tells it apart; each term made gets the next one, children before their parent,
and the `some` around the result last. Where `instantiateCore` would need anything else (a large
number, too many bound variables, a term without an allocation number) the operation gives up
(`none`), and the program goes on with `instantiateCore`; the allocation numbers it used until then
stay used. `rust/src/instantiate.rs` is the same, step for step. -/

namespace Inst

/-- Allocation numbers; an error is giving up. -/
abbrev M := ExceptT Unit (StateM Nat)

instance : MonadLiftT Option M where
  monadLift | some a => pure a | none => throw ()

def make (tag : Nat) (fs : Array Val) (s : ByteArray) : M Val :=
  modifyGet fun i => (.ctor tag fs s (i + 1), i + 1)

def ctorOf : Val → Option (Nat × Array Val × ByteArray × Nat)
  | .ctor t fs s id => some (t, fs, s, id)
  | _ => none

def idOf (id : Nat) : Option Nat := if id = 0 then none else some id

def dataOf (s : ByteArray) : Option UInt64 := (readBytes s 0 8).toOption
def range (d : UInt64) : Nat := (d >>> 44).toNat
def depth (d : UInt64) : UInt64 := (d >>> 32) &&& 255
def flags (d : UInt64) : UInt64 := d &&& ((15 : UInt64) <<< 40)

def le (d : UInt64) : ByteArray := ⟨(Array.range 8).map fun i => (d >>> (8 * i).toUInt64).toUInt8⟩

def mkData (h : UInt32) (range : Nat) (depth flags : UInt64) : Option UInt64 :=
  if range > 1048575 then none
  else some (h.toUInt64 ||| (min depth 255 <<< 32) ||| flags ||| (range.toUInt64 <<< 44))

/-- Whether `x` is the same term as `y`. -/
def same (x y : Val) : Option Bool := do
  let (_, _, _, i) ← ctorOf x
  let (_, _, _, j) ← ctorOf y
  return (← idOf i) == (← idOf j)

/-- A natural number below 2^64, as the runtime reads one (`B::small_nat`). -/
def smallNat : Val → Option Nat
  | .nat n => if n < 2 ^ 64 then some n else none
  | .ctor t #[] _ _ => some t
  | .erased => some 0
  | _ => none

def bvar (i : Nat) : M Val := do
  if i ≥ 2 ^ 62 then throw ()
  let d ← mkData (mixHash 7 i.toUInt64).toUInt32 (i + 1) 0 0
  make 0 #[.nat i] (le d)

def nameHash (n : Val) : Option UInt64 := do
  if let .nat 0 := n then return 1723
  let (_, fs, s, _) ← ctorOf n
  if fs.isEmpty then return 1723
  (readBytes s 0 8).toOption

inductive Leaf where
  | inst (subst : Array Val) (rev : Bool)
  | lift (s d : Nat)
  /-- The constants and sorts with level parameters, in the order that `leaves` finds them. -/
  | given (rs : Array Val)

def levelParam (d : UInt64) : Bool := d &&& ((1 : UInt64) <<< 43) != 0

def Leaf.skip : Leaf → UInt64 → Nat → Bool
  | .inst .., d, o => o ≥ range d
  | .lift s _, d, o => s + o ≥ range d
  | .given _, d, _ => !levelParam d

/-- The cache, and how many of the replacements `given` were used. -/
abbrev Run := StateT (Std.HashMap (Nat × Nat) Val × Nat) M

mutual

partial def lift (e : Val) (s d : Nat) : M Val := do
  let (_, _, sc, _) ← ctorOf e
  let dd ← dataOf sc
  if d = 0 || s ≥ range dd then return e
  (go (.lift s d) e 0).run' ({}, 0)

partial def go (leaf : Leaf) (e : Val) (o : Nat) : Run Val := do
  let (tag, fs, sc, id) ← ctorOf e
  let d ← dataOf sc
  if leaf.skip d o then return e
  let key := (← idOf id, o)
  if let some r := (← get).1[key]? then return r
  let r ← node leaf e tag fs sc o
  modify fun (c, k) => (c.insert key r, k)
  return r

partial def node (leaf : Leaf) (e : Val) (tag : Nat) (fs : Array Val) (sc : ByteArray) (o : Nat) :
    Run Val := do
  let field (i : Nat) : Run Val := fs[i]?
  let data (x : Val) : Run UInt64 := do let (_, _, s, _) ← ctorOf x; dataOf s
  let sameAs (x y : Val) : Run Bool := same x y
  let isCtor (x : Val) : Run Unit := do let _ ← ctorOf x
  if let .given rs := leaf then
    if tag = 3 || tag = 4 then
      let (c, k) ← get
      let r ← rs[k]?
      set (c, k + 1)
      return r
    if tag = 0 then return e
  match tag with
  | 0 =>
    let i ← smallNat (← field 0)
    match leaf with
    | .inst subst rev =>
      let n := subst.size
      if i < o then return e
      else if i < o + n then
        let k := i - o
        let v ← if rev then subst[n - 1 - k]? else subst[k]?
        lift v 0 o
      else bvar (i - n)
    | .lift s d => if i ≥ s + o then bvar (i + d) else return e
    | .given _ => return e
  | 5 =>
    let f ← field 0; let a ← field 1
    isCtor f; isCtor a
    let f2 ← go leaf f o
    let a2 ← go leaf a o
    if ← sameAs f2 f then if ← sameAs a2 a then return e
    let df ← data f2; let da ← data a2
    let dep := max (depth df) (depth da) + 1
    let r := max (range df) (range da)
    let h := mixHash32 df.toUInt32 da.toUInt32
    let nd := flags (df ||| da) ||| h.toUInt64 ||| (min dep 255 <<< 32) ||| (r.toUInt64 <<< 44)
    make 5 #[f2, a2] (le nd)
  | 6 | 7 =>
    let n ← field 0; let t ← field 1; let b ← field 2
    isCtor t; isCtor b
    let t2 ← go leaf t o
    let b2 ← go leaf b (o + 1)
    if ← sameAs t2 t then if ← sameAs b2 b then return e
    let dt ← data t2; let db ← data b2
    let h := mixHash32 (mixHash32 (if tag = 6 then 29 else 31) dt.toUInt32) db.toUInt32
    let nd ← mkData h (max (range dt) (range db - 1)) (max (depth dt) (depth db) + 1) (flags (dt ||| db))
    let bi ← sc[8]?
    make tag #[n, t2, b2] ((le nd).push bi)
  | 8 =>
    let n ← field 0; let t ← field 1; let v ← field 2; let b ← field 3
    isCtor t; isCtor v; isCtor b
    let t2 ← go leaf t o
    let v2 ← go leaf v o
    let b2 ← go leaf b (o + 1)
    if ← sameAs t2 t then if ← sameAs v2 v then if ← sameAs b2 b then return e
    let dt ← data t2; let dv ← data v2; let db ← data b2
    let nondep ← sc[8]?
    let h := mixHash32 (mixHash32 (mixHash32 (if nondep != 0 then 41 else 37) dt.toUInt32) dv.toUInt32)
      db.toUInt32
    let r := max (max (range dt) (range dv)) (range db - 1)
    let nd ← mkData h r (max (max (depth dt) (depth dv)) (depth db) + 1) (flags (dt ||| dv ||| db))
    make 8 #[n, t2, v2, b2] ((le nd).push nondep)
  | 10 =>
    let k ← field 0; let b ← field 1
    isCtor b
    let b2 ← go leaf b o
    if ← sameAs b2 b then return e
    let db ← data b2
    let nd ← mkData (mixHash32 19 db.toUInt32) (range db) (depth db + 1) (flags db)
    make 10 #[k, b2] (le nd)
  | 11 =>
    let s ← field 0; let i ← field 1; let b ← field 2
    isCtor b
    let b2 ← go leaf b o
    if ← sameAs b2 b then return e
    let db ← data b2
    let hs ← nameHash s
    let hi ← smallNat i
    let h := mixHash32 (mixHash 23 (mixHash hs hi.toUInt64)).toUInt32 db.toUInt32
    let nd ← mkData h (range db) (depth db + 1) (flags db)
    make 11 #[s, i, b2] (le nd)
  | _ => return e

end

/-- `instantiate` with `vs`, from the last if `rev`: `some` of the result, or `none`. -/
def run (e : Val) (vs : Array Val) (rev : Bool) (ids : Nat) : Val × Nat :=
  let act : M Val := do
    let (_, _, sc, _) ← ctorOf e
    let d ← dataOf sc
    let r ← if vs.isEmpty || range d = 0 then pure e else (go (.inst vs rev) e 0).run' ({}, 0)
    make 1 #[r] .empty
  match act.run.run ids with
  | (.ok v, ids) => (v, ids)
  | (.error _, ids) => (.ctor 0 #[], ids)

partial def collect (e : Val) (o : Nat) : StateT (Std.HashSet (Nat × Nat) × Array Val) M Unit := do
  let (tag, fs, sc, id) ← ctorOf e
  let d ← dataOf sc
  if !levelParam d then return
  let key := (← idOf id, o)
  if (← get).1.contains key then return
  modify fun (s, out) => (s.insert key, out)
  let f (i : Nat) : StateT (Std.HashSet (Nat × Nat) × Array Val) M Val := fs[i]?
  match tag with
  | 3 | 4 => modify fun (s, out) => (s, out.push e)
  | 5 => collect (← f 0) o; collect (← f 1) o
  | 6 | 7 => collect (← f 1) o; collect (← f 2) (o + 1)
  | 8 => collect (← f 1) o; collect (← f 2) o; collect (← f 3) (o + 1)
  | 10 => collect (← f 1) o
  | 11 => collect (← f 2) o
  | _ => return

/-- The operation `leaves`. -/
def leaves (e : Val) (ids : Nat) : Val × Nat :=
  let act : M Val := do
    let ((), (_, out)) ← (collect e 0).run ({}, #[])
    make 1 #[.array out] .empty
  match act.run.run ids with
  | (.ok v, ids) => (v, ids)
  | (.error _, ids) => (.ctor 0 #[], ids)

/-- The operation `replaceLeaves`. -/
def replaceLeaves (e : Val) (rs : Array Val) (ids : Nat) : Val × Nat :=
  let act : M Val := do
    let r ← (go (.given rs) e 0).run' ({}, 0)
    make 1 #[r] .empty
  match act.run.run ids with
  | (.ok v, ids) => (v, ids)
  | (.error _, ids) => (.ctor 0 #[], ids)

end Inst

def Sys.eval (t : TaskId) (op : Sys) (args : Array Val) (ids : Nat) (h : Heap) :
    Except CoreTrap (Val × Nat × Heap) :=
  match op, args with
  | .mkRef, #[v] => .ok (.ref t h.refs.size, ids, { h with refs := h.refs.push v })
  | .getRef, #[r] => do
    let i ← owned t r
    if hi : i < h.refs.size then return (h.refs[i], ids, h) else throw .danglingRef
  | .takeRef, #[r] => do
    let i ← owned t r
    if hi : i < h.refs.size then
      return (h.refs[i], ids, { h with refs := h.refs.setIfInBounds i .erased })
    else throw .danglingRef
  | .setRef, #[r, v] => do
    let i ← owned t r
    if i < h.refs.size then
      return (.unit, ids, { h with refs := h.refs.setIfInBounds i v })
    else throw .danglingRef
  | .swapRef, #[r, v] => do
    let i ← owned t r
    if hi : i < h.refs.size then
      return (h.refs[i], ids, { h with refs := h.refs.setIfInBounds i v })
    else throw .danglingRef
  | .mkThunk, #[f] => .ok (.thunk t h.thunks.size, ids, { h with thunks := h.thunks.push (.suspended f) })
  | .thunkPure, #[v] => .ok (.thunk t h.thunks.size, ids, { h with thunks := h.thunks.push (.done v) })
  | .addr, #[v] => let (a, ids) := addrOf v ids; .ok (a, ids, h)
  | .threadPure, #[v] =>
    let (i, h) := h.newCell (.done v)
    .ok (.cell t i, ids, h)
  | .threadSpawn, #[f] =>
    let (i, h) := h.newCell (.pending [])
    .ok (.cell t i, ids, h.wake .unit [.applyTo f, .finish i])
  | .threadMap, #[f, x] => do
    let j ← owned t x
    let (i, h) := h.newCell (.pending [])
    return (.cell t i, ids, ← h.onCell j [.applyTo f, .finish i])
  | .threadBind, #[f, x] => do
    let j ← owned t x
    let (i, h) := h.newCell (.pending [])
    return (.cell t i, ids, ← h.onCell j [.applyTo f, .wait, .finish i])
  | .threadMapIO, #[f, x] => do
    let j ← owned t x
    let (i, h) := h.newCell (.pending [])
    return (.cell t i, ids, ← h.onCell j [.applyTo f, .app #[.unit], .finish i])
  | .threadBindIO, #[f, x] => do
    let j ← owned t x
    let (i, h) := h.newCell (.pending [])
    return (.cell t i, ids, ← h.onCell j [.applyTo f, .app #[.unit], .wait, .finish i])
  | .threadState, #[x] => do
    match h.cells[← owned t x]? with
    | some (.done _) => return (.uint .u8 2, ids, h)
    | some (.pending _) => return (.uint .u8 0, ids, h)
    | none => throw .danglingRef
  | .newCell, #[] =>
    let (i, h) := h.newCell (.pending [])
    .ok (.ctor promiseTag #[.cell t i] .empty (ids + 1), ids + 1, h)
  | .resolveCell, #[v, x] => do
    let x ← promiseResult x
    return (.unit, ids + 1, ← h.finish (← owned t x) (.ctor 1 #[v] .empty (ids + 1)))
  | .output, #[s] => do return (.unit, ids, { h with output := h.output.push (← s.str?) })
  | .writeFile, #[k, pos, b] => do
    let k ← k.nat?
    if k ≥ h.files then throw .outOfRange
    return (.unit, ids, { h with writes := h.writes.push (k, ← pos.nat?, ← b.bytes?) })
  | .panic, #[d, s] => do return (d, ids, { h with output := h.output.push (← s.str?) })
  | .initializing, #[] => .ok (.bool !h.initialized, ids, h)
  | .mkCtor, #[tag, fs, n] => do
    let fs ← fs.array?; let n ← n.nat?
    return (.ctor (← tag.nat?) fs (if n = 0 then .empty else zeros n) (ids + 1), ids + 1, h)
  | .endInit, #[] => .ok (.unit, ids, { h with initialized := true })
  | .instantiate, #[e, vs, rev] => do
    let (r, ids) := Inst.run e (← vs.array?) ((← rev.uint? .u8) != 0) ids
    return (r, ids, h)
  | .cacheFind, #[k, n] => do
    let k ← k.uint? .u64
    for (k', n', v) in h.cache do
      if k' == k.toNat then
        if ← nameEq n' n then return (.ctor 1 #[v] .empty (ids + 1), ids + 1, h)
    return (.ctor 0 #[], ids, h)
  | .cacheAdd, #[k, n, v] => do
    let k ← k.uint? .u64
    return (.unit, ids, { h with cache := h.cache.push (k.toNat, n, v) })
  | .leaves, #[e] => let (r, ids) := Inst.leaves e ids; .ok (r, ids, h)
  | .replaceLeaves, #[e, rs] => do
    let (r, ids) := Inst.replaceLeaves e (← rs.array?) ids
    return (r, ids, h)
  | .findFunction, #[set, n] => do
    match Functions.find h.functions (← set.bytes?) n with
    | none => return (.ctor 0 #[], ids, h)
    | some (arity, f) =>
      let found := .ctor 0 #[n, .nat arity, .clo f #[]] .empty (ids + 1)
      return (.ctor 1 #[found] .empty (ids + 2), ids + 2, h)
  | .askFile, #[p] => do
    let p ← p.str?
    return (.bytes ((h.answers.find? (·.1 == p)).map (·.2) |>.getD ⟨#[0]⟩), ids, h)
  | _, _ => .error .primArity

/-- The thread that a stack belongs to: the cell that will hold its result, plus 1. -/
def threadOf : List Frame → Nat
  | [.finish i] => i + 1
  | _ :: stack => threadOf stack
  | [] => 0

/-- Wait for cell `i`, then continue with `stack`. -/
def waitCell (i : Nat) (stack : List Frame) (ids : Nat) (h : Heap) : Act :=
  match h.cells[i]? with
  | some (.done v) => .local { control := .ret v, stack, ids, heap := h }
  | some (.pending _) => check (h.onCell i stack) (dispatch ids)
  | none => .trap .danglingRef

/-! ## Steps -/

/-- Evaluate `e` in `env`, binding its result in `b`. -/
@[inline] def evalExpr (prog : Program) (t : TaskId) (stack : List Frame) (ids : Nat) (heap : Heap)
    (env : Array Val) (joins : List JoinPoint) (b : Body) (e : Expr) : Act :=
  let vars (xs : Array Var) (k : Array Val → Act) : Act :=
    match readAll env xs with
    | some vs => k vs
    | none => .trap .unboundVar
  match e with
  | .lit v => .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .proj i x => read env x fun
    | .ctor _ fs _ _ =>
      if h : i < fs.size then
        let v := fs[i]
        let env := after env x
        .local { control := .run (env.push v) joins b, stack, ids, heap }
      else .trap .fieldOutOfRange
    | _ => .trap .notCtor
  | .prim p #[x] => read env x fun vx =>
    let env := after env x
    check (p.eval1 vx) fun v => .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .prim p #[x, y] => read env x fun vx => read env y fun vy =>
    let env := after (after env x) y
    check (p.eval2 vx vy) fun v => .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .prim p #[x, y, z] => read env x fun vx => read env y fun vy => read env z fun vz =>
    let env := after (after (after env x) y) z
    check (p.eval3 vx vy vz) fun v =>
      .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .prim p xs => vars xs fun vs =>
    let env := afterAll env xs
    check (p.eval vs) fun v => .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .fap f xs => vars xs fun vs =>
    let env := afterAll env xs
    enter prog f vs (pushBind env joins b stack) ids heap
  | .const f =>
    match heap.consts[f]? with
    | some (some v) => .local { control := .run (env.push v) joins b, stack, ids, heap }
    | _ => enter prog f #[] (.const f :: pushBind env joins b stack) ids heap
  | .ctor tag xs scalars => vars xs fun vs =>
    let env := afterAll env xs
    let ids := ids + 1
    let s := if scalars = 0 then .empty else zeros scalars
    .local { control := .run (env.push (.ctor tag vs s ids)) joins b, stack, ids, heap }
  | .getScalar ty word offset x => read env x fun
    | .ctor _ fs s _ => check (scalarAt fs.size word offset) fun at_ =>
      check (readBytes s at_ ty.bytes) fun n =>
      .local { control := .run ((after env x).push (.uint ty n)) joins b, stack, ids, heap }
    | _ => .trap .notCtor
  | .getFloat word offset x => read env x fun
    | .ctor _ fs s _ => check (scalarAt fs.size word offset) fun at_ =>
      check (readBytes s at_ 8) fun n =>
      .local { control := .run ((after env x).push (.float n)) joins b, stack, ids, heap }
    | _ => .trap .notCtor
  | .arrGetD d xs i => read env d fun vd => read env xs fun vxs => read env i fun vi =>
    check vxs.array? fun a => check vi.nat? fun n =>
      let v := a[n]?.getD vd
      let env := after (after (after env d) xs) i
      .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .unbox ty x => read env x fun v => check (v.uint? ty) fun n =>
    .local { control := .run (env.push (.uint ty n)) joins b, stack, ids, heap }
  | .pap f xs => vars xs fun vs =>
    let env := afterAll env xs
    if h : f < prog.size then
      if vs.size < prog[f].arity then
        .local { control := .run (env.push (.clo f vs)) joins b, stack, ids, heap }
      else .trap .arityMismatch
    else .trap .unknownFn
  | .ap x ys => read env x fun f => vars ys fun vs =>
    let env := afterAll (after env x) ys
    applyClosure prog f vs (pushBind env joins b stack) ids heap
  | .setConst f x => read env x fun v =>
    let env := after env x
    let consts := if f < heap.consts.size then heap.consts
      else heap.consts ++ Array.replicate (f + 1 - heap.consts.size) none
    .local { control := .run (env.push .unit) joins b, stack, ids,
             heap := { heap with consts := consts.setIfInBounds f (some v) } }
  | .sys op xs => vars xs fun vs =>
    let env := afterAll env xs
    check (op.eval t vs ids heap) fun (v, ids, heap) =>
      .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .force x => read env x fun v =>
    let env := after env x
    match v with
    | .thunk o i =>
      if o = t then
        match heap.thunks[i]? with
        | some (.done v) => .local { control := .run (env.push v) joins b, stack, ids, heap }
        | some (.suspended f) =>
          .local { control := .apply f #[.unit],
                   stack := .thunk i :: pushBind env joins b stack, ids, heap }
        | none => .trap .danglingRef
      else .trap .foreignRef
    | _ => .trap .notThunk
  | .wait x => read env x fun v =>
    let env := after env x
    check (owned t v) fun i => waitCell i (pushBind env joins b stack) ids heap
  | .thread => .local { control := .run (env.push (.uint .u64 (threadOf stack).toUInt64)) joins b, stack, ids, heap }
  | .spawn x => read env x fun f =>
    .spawn heap.kids { control := .apply f #[.unit] }
      { control := .run (env.push (.task (t.child heap.kids))) joins b, stack, ids,
        heap := { heap with kids := heap.kids + 1 } }
  | .newPromise =>
    .newPromise heap.proms
      { control := .run (env.push (.promise (t, heap.proms))) joins b, stack, ids,
        heap := { heap with proms := heap.proms + 1 } }
  | .resolve p x => read env p fun vp => read env x fun v =>
    match vp with
    | .promise p => .resolve p v { control := .run (env.push .unit) joins b, stack, ids, heap }
    | _ => .trap .notPromise
  | .await x => read env x fun
    | .task u => .awaitTask u fun v => { control := .run (env.push v) joins b, stack, ids, heap }
    | .promise p => .awaitPromise p fun v => { control := .run (env.push v) joins b, stack, ids, heap }
    | _ => .trap .notAwaitable
  | .memo x => read env x fun f =>
    match f.toData? with
    | some key => .memo key fun v => { control := .run (env.push v) joins b, stack, ids, heap }
    | none => .trap .notData

def lookupAlt (tag : Nat) : List (Nat × Body) → Option Body → Option Body
  | [], d => d
  | (t, b) :: alts, d => if t = tag then some b else lookupAlt tag alts d

/-- Continue with the returned value `v`. -/
@[inline] def returnTo (prog : Program) (v : Val) (stack : List Frame) (ids : Nat) (heap : Heap) : Act :=
  match stack with
  | .bind env joins b :: stack => .local { control := .run (env.push v) joins b, stack, ids, heap }
  | .app args :: stack => applyClosure prog v args stack ids heap
  | .applyTo f :: stack => applyClosure prog f #[v] stack ids heap
  | .const f :: stack =>
    let consts := if f < heap.consts.size then heap.consts
      else heap.consts ++ Array.replicate (f + 1 - heap.consts.size) none
    .local { control := .ret v, stack, ids,
             heap := { heap with consts := consts.setIfInBounds f (some v) } }
  | .thunk i :: stack =>
    .local { control := .ret v, stack, ids,
             heap := { heap with thunks := heap.thunks.setIfInBounds i (.done v) } }
  | .wait :: stack =>
    match v with
    | .cell _ i => waitCell i stack ids heap
    | _ => .trap .notCell
  | .finish i :: _ => check (heap.finish i v) (dispatch ids)
  | [] => dispatch ids { heap with result := some v }

/-- The next action of task `t` in configuration `c`. -/
def act (prog : Program) (t : TaskId) (c : Cfg) : Act :=
  match c with
  | { control := .ret v, stack, ids, heap } => returnTo prog v stack ids heap
  | { control := .apply f args, stack, ids, heap } => applyClosure prog f args stack ids heap
  | { control := .run env joins body, stack, ids, heap } =>
    match body with
    | .bind e b => evalExpr prog t stack ids heap env joins b e
    | .drop x b => .local { control := .run (env.setIfInBounds x .erased) joins b, stack, ids, heap }
    | .setField x i y b => read env ⟨x, true⟩ fun vx => read env y fun v =>
      let env := after (env.setIfInBounds x .erased) y
      match vx with
      | .ctor tag fs s id =>
        if i < fs.size then
          let env := env.setIfInBounds x (.ctor tag (fs.setIfInBounds i v) s id)
          .local { control := .run env joins b, stack, ids, heap }
        else .trap .fieldOutOfRange
      | _ => .trap .notCtor
    | .setScalar x word offset width y b => read env ⟨x, true⟩ fun vx => read env y fun v =>
      let env := after (env.setIfInBounds x .erased) y
      match vx with
      | .ctor tag fs s id => check (scalarAt fs.size word offset) fun at_ =>
        check (writeScalar s at_ width v) fun s =>
        .local { control := .run (env.setIfInBounds x (.ctor tag fs s id)) joins b, stack, ids, heap }
      | _ => .trap .notCtor
    | .setTag x tag b => read env ⟨x, true⟩ fun vx =>
      match vx with
      | .ctor _ fs s id =>
        .local { control := .run (env.setIfInBounds x (.ctor tag fs s id)) joins b, stack, ids, heap }
      | _ => .trap .notCtor
    | .ret x => read env x fun v => .local { control := .ret v, stack, ids, heap }
    | .join arity body b =>
      .local { control := .run env ({ depth := env.size, arity, body } :: joins) b, stack, ids, heap }
    | .jmp j ys =>
      match joins.drop j, readAll env ys with
      | jp :: joins, some vs =>
        if vs.size = jp.arity then
          let env := afterAll env ys
          .local { control := .run (env.shrink jp.depth ++ vs) joins jp.body, stack, ids, heap }
        else .trap .arityMismatch
      | [], _ => .trap .unknownJoin
      | _, none => .trap .unboundVar
    | .case x alts dflt => read env ⟨x, false⟩ fun v =>
      let branch (tag : Nat) : Act :=
        match lookupAlt tag alts dflt with
        | some b => .local { control := .run env joins b, stack, ids, heap }
        | none => .trap .noAlternative
      match v with
      | .ctor tag _ _ _ => branch tag
      | .uint _ n => branch n.toNat
      | .nat n => branch n
      | _ => .trap .notCtor
    | .unreachable => .trap .unreachable
    | .missing name => .trap (.missing name)

def lang (prog : Program) : Lang where
  Cfg := Cfg
  Val := Val
  Err := CoreTrap
  Key := Data
  act := act prog
  memoCfg key := { control := .apply key.toVal #[.unit] }

/-- Start by calling function `f`. -/
def initial (prog : Program) (f : FnId) (args : Array Val) : State (lang prog) :=
  .init (L := lang prog) { control := .apply (.clo f #[]) args }

/-! ## Reference isolation -/

theorem owned_foreign (t owner : TaskId) (i : Nat) (ho : owner ≠ t) :
    owned t (.ref owner i) = .error .foreignRef := by
  simp [owned, ho]

/-- Reading a reference of another task traps, whatever else is going on. -/
theorem getRef_foreign (t owner : TaskId) (i ids : Nat) (h : Heap) (ho : owner ≠ t) :
    Sys.getRef.eval t #[.ref owner i] ids h = .error .foreignRef := by
  show (owned t (.ref owner i) >>= _) = _
  rw [owned_foreign t owner i ho]; rfl

/-- Writing a reference of another task traps. -/
theorem setRef_foreign (t owner : TaskId) (i ids : Nat) (v : Val) (h : Heap) (ho : owner ≠ t) :
    Sys.setRef.eval t #[.ref owner i, v] ids h = .error .foreignRef := by
  show (owned t (.ref owner i) >>= _) = _
  rw [owned_foreign t owner i ho]; rfl

end LeanMachine.Core
