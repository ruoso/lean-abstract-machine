import LeanMachine.FromIR
import LeanMachine.Run
import LeanMachine.Support

/-!
# Compiled Lean functions, run on the machine

Each test translates the IR that Lean's compiler produced for a function, runs it,
and compares the result with Lean's own evaluation. A mismatch fails the build.
-/

namespace LeanMachine.IRTest

open LeanMachine.Core

/-- How the compiler represents a value of this type. -/
class ToVal (α : Type) where
  toVal : α → Val
export ToVal (toVal)

instance : ToVal Nat := ⟨.nat⟩
instance : ToVal Bool := ⟨.bool⟩
instance : ToVal UInt8 := ⟨fun n => .uint .u8 n.toUInt64⟩
instance : ToVal UInt64 := ⟨.uint .u64⟩
instance : ToVal UInt32 := ⟨fun n => .uint .u32 n.toUInt64⟩
instance : ToVal Int := ⟨.int⟩
instance : ToVal Float := ⟨.ofFloat⟩
instance : ToVal Unit := ⟨fun _ => .unit⟩
instance : ToVal Char := ⟨.char⟩
instance : ToVal String := ⟨.str⟩
instance [ToVal α] : ToVal (Array α) := ⟨fun xs => .array (xs.map toVal)⟩
instance [ToVal α] [ToVal β] : ToVal (α × β) := ⟨fun (a, b) => .ctor 0 #[toVal a, toVal b]⟩
instance [ToVal α] : ToVal (Option α) := ⟨fun
  | none => .ctor 0 #[]
  | some a => .ctor 1 #[toVal a]⟩
instance [ToVal α] : ToVal (List α) := ⟨fun l => .ofList (l.map toVal)⟩

/-- Run `f` on the machine and compare with `expected`. Nothing may be left untranslated. -/
def check [ToVal α] (f : Lean.Name) (args : Array Val) (expected : α) : Lean.CoreM Unit := do
  let r ← Lean.ofExcept (FromIR.translate (← Lean.getEnv) f)
  unless r.missing.isEmpty do throwError "not translated: {r.missing}"
  let got := run r.program 0 args (fuel := 10000000)
  unless got == .success (toVal expected) do
    throwError "{f}: expected {repr (toVal expected)}, got {repr got}"

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval check ``fib #[toVal 0] (fib 0)
#eval check ``fib #[toVal 1] (fib 1)
#eval check ``fib #[toVal 20] (fib 20)

def fibIf (n : Nat) : Nat := if n < 2 then n else fibIf (n - 1) + fibIf (n - 2)

#eval check ``fibIf #[toVal 15] (fibIf 15)

/-- Fixed-width arithmetic that wraps around. -/
def mix (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | n + 1 => mix (seed * 6364136223846793005 + 1442695040888963407) n

#eval check ``mix #[toVal (7 : UInt64), toVal 50] (mix 7 50)
#eval check ``mix #[toVal (0 : UInt64), toVal 0] (mix 0 0)

def wrap (a b : UInt8) : UInt8 × Bool := (a - b, a < b)

#eval check ``wrap #[toVal (3 : UInt8), toVal (5 : UInt8)] (wrap 3 5)
#eval check ``wrap #[toVal (5 : UInt8), toVal (3 : UInt8)] (wrap 5 3)

/-- The compiler gives this a join point, and updates cells in place when it can. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

-- The compiler implements `foldr` with an array.
def sort (xs : List Nat) : List Nat := xs.foldr insert []

#eval check ``sort #[toVal [5, 3, 9, 1, 5, 0, 7]] (sort [5, 3, 9, 1, 5, 0, 7])
#eval check ``sort #[toVal ([] : List Nat)] (sort [])

def joined (a b : Nat) (o : Option Nat) : Nat :=
  let x := match o with
    | some v => if v < a then v else a
    | none => b
  x * x + a

#eval check ``joined #[toVal 5, toVal 7, toVal (some 3)] (joined 5 7 (some 3))
#eval check ``joined #[toVal 5, toVal 7, toVal (some 9)] (joined 5 7 (some 9))
#eval check ``joined #[toVal 5, toVal 7, toVal (none : Option Nat)] (joined 5 7 none)

/-- Closures: one captures a variable, one is a primitive passed as a function. -/
@[noinline] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
@[noinline] def fold (f : Nat → Nat → Nat) (z : Nat) (xs : List Nat) : Nat := xs.foldl f z
def closures (a b : Nat) : Nat := fold Nat.add (twice (fun x => x * a + b) 1) [a, b, 10]

#eval check ``closures #[toVal 3, toVal 4] (closures 3 4)

/-- `Bool`s stored in a list go through a boxed version of the predicate. -/
@[noinline] def mapBool (f : Nat → Bool) (xs : List Nat) : List Bool := xs.map f
def flags (k : Nat) (xs : List Nat) : List Bool := mapBool (fun x => decide (x % k = 0)) xs

#eval check ``flags #[toVal 3, toVal [0, 1, 2, 3, 6]] (flags 3 [0, 1, 2, 3, 6])

/-! ## Arrays -/

def bump (xs : Array Nat) (i : Nat) : Array Nat :=
  if h : i < xs.size then xs.set i (xs[i] + 1) else xs.push 0

#eval check ``bump #[toVal #[1, 2, 3], toVal 1] (bump #[1, 2, 3] 1)
#eval check ``bump #[toVal #[1, 2, 3], toVal 3] (bump #[1, 2, 3] 3)

/-- The original must survive the update. -/
def both (xs : Array Nat) : Array Nat × Array Nat := (xs.map (· + 1), xs)

#eval check ``both #[toVal #[1, 2, 3]] (both #[1, 2, 3])

def quicksort (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

#eval check ``quicksort #[toVal #[5, 3, 9, 1, 5, 0, 7, 2]] (quicksort #[5, 3, 9, 1, 5, 0, 7, 2])

def sieve (n : Nat) : List Nat := Id.run do
  let mut prime := Array.replicate (n + 1) true
  for i in [2:n + 1] do
    if prime[i]! then
      for j in [i * i:n + 1] do
        if j % i = 0 then prime := prime.set! j false
  return (List.range (n + 1)).filter fun i => i ≥ 2 && prime[i]!

#eval check ``sieve #[toVal 50] (sieve 50)

/-- Indices out of range: reads give the default, writes do nothing. -/
def outside (xs : Array Nat) (i : Nat) : Nat × Array Nat × Option Nat × Array Nat :=
  (xs.getD i 42, xs.setIfInBounds i 7, xs[i]?, xs.swapIfInBounds 0 i)

#eval check ``outside #[toVal #[1, 2], toVal 1] (outside #[1, 2] 1)
#eval check ``outside #[toVal #[1, 2], toVal 2] (outside #[1, 2] 2)

/-! ## Strings -/

def greet (names : Array String) : String :=
  names.foldl (fun acc s => acc ++ s.toUpper ++ ", ") "hello "

#eval check ``greet #[toVal #["ana", "josé", ""]] (greet #["ana", "josé", ""])

def words (s : String) : List String := s.splitOn " "

#eval check ``words #[toVal "a bc  é→😀 "] (words "a bc  é→😀 ")

def digits (n : Nat) : String := toString n ++ "!" ++ String.ofList ['a', 'é', '😀']

#eval check ``digits #[toVal 7] (digits 7)
#eval check ``digits #[toVal (10 ^ 25)] (digits (10 ^ 25))

def commas (xs : List String) : String × Nat × Bool :=
  let s := ", ".intercalate xs
  (s, s.length, s < "b")

#eval check ``commas #[toVal ["x", "é", "z"]] (commas ["x", "é", "z"])

/-- The raw operations, for any position: in the middle of a character or past the end too. -/
def probe (s : String) (i : Nat) : List Nat × List String × Option Char × List Bool :=
  let p : String.Pos.Raw := ⟨i⟩
  ([(p.get s).toNat, (p.next s).byteIdx, (p.prev s).byteIdx],
   [p.set s 'x', p.set s '→', p.extract s ⟨i + 2⟩, p.extract s s.rawEndPos,
    (0 : String.Pos.Raw).extract s p],
   p.get? s, [p.atEnd s, p.isValid s])

#eval show Lean.CoreM Unit from do
  for s in ["", "a", "aé→😀b"] do
    for i in [0:s.utf8ByteSize + 3] do
      check ``probe #[toVal s, toVal i] (probe s i)

/-- Fixed-width operations, including division by zero and shifts past the width. -/
def bits (a b : UInt8) : List UInt8 × UInt64 × List Bool :=
  ([a / b, a % b, a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b, ~~~a, -a, a.log2],
   a.toUInt64 * 1000, [a == b, a < b, a ≤ b])

#eval show Lean.CoreM Unit from do
  for (a, b) in [(0, 0), (200, 0), (200, 3), (3, 200), (255, 9), (1, 8)] do
    check ``bits #[toVal (a : UInt8), toVal (b : UInt8)] (bits a b)

def natBits (a b : Nat) : List Nat :=
  [a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b, a.gcd b, a.log2, a.pred, a - b, a / b, a % b, a ^ b]

#eval show Lean.CoreM Unit from do
  for (a, b) in [(0, 0), (12, 0), (0, 5), (12, 10), (2 ^ 70 + 9, 67)] do
    check ``natBits #[toVal a, toVal b] (natBits a b)

def strict (a b : Bool) : List Bool := [strictAnd a b, strictOr a b]

#eval show Lean.CoreM Unit from do
  for (a, b) in [(true, true), (true, false), (false, true), (false, false)] do
    check ``strict #[toVal a, toVal b] (strict a b)

def shrink (xs : Array Nat) : List Nat × Array Nat × Nat :=
  (xs.toList, xs.pop.pop, (Array.emptyWithCapacity 4 |>.push xs[0]!).size)

#eval check ``shrink #[toVal #[4, 5, 6]] (shrink #[4, 5, 6])
#eval check ``shrink #[toVal #[4]] (shrink #[4])

/-- Searching and comparing, which work on ranges of bytes. -/
def search (s t : String) : List Bool × UInt64 × List String :=
  ([s.startsWith t, s.endsWith t, s.contains t, s == t], s.hash,
   [s.replace t "-", s.push 'é', (s.dropWhile (· == 'a')).toString, s.trimAscii.toString])

#eval show Lean.CoreM Unit from do
  for (s, t) in [("", "a"), ("abcab", "ab"), ("é→é", "é"), (" aab ", "aab"), ("ab", "abc")] do
    check ``search #[toVal s, toVal t] (search s t)

/-- References, including one whose old value is not used. -/
def counter (n : Nat) : BaseIO (Nat × Nat) := do
  let r ← IO.mkRef 1
  for i in [0:n] do r.modify (· + i)
  let a ← r.get
  discard <| r.swap 100
  return (a, ← r.get)

#eval show Lean.CoreM Unit from do
  check ``counter #[toVal 5, .unit] (← counter 5)

/-- Constructors with scalar fields of different sizes, updated one at a time. -/
structure Mixed where
  a : UInt8
  b : UInt64
  name : String
  c : Bool
  d : Float
  e : UInt32
  f : USize

def mixed (s : String) (x : UInt64) (more : Bool) : List UInt64 × String × Bool × Float :=
  let m : Mixed := { a := x.toUInt8, b := x * 3, name := s, c := more, d := 0.5, e := x.toUInt32, f := x.toUSize }
  let m := if more then { m with b := m.b + 1, d := m.d * 3, name := m.name ++ "!" } else m
  let m := { m with a := m.a + 250, f := m.f ^^^ 5 }
  ([m.a.toUInt64, m.b, m.e.toUInt64, m.f.toUInt64], m.name, m.c, m.d)

#eval show Lean.CoreM Unit from do
  for (x, more) in [(0, true), (7, false), (0xfedcba9876543210, true)] do
    check ``mixed #[toVal "n", toVal (x : UInt64), toVal more] (mixed "n" x more)

def ints (a b : Int) : List Int × List Bool × Nat :=
  ([a + b, a - b, a * b, a / b, a % b, a.tdiv b, a.tmod b, -a], [a < b, a ≤ b, a == b], a.natAbs)

#eval show Lean.CoreM Unit from do
  for (a, b) in [(0, 0), (7, 2), (-7, 2), (7, -2), (-7, -2), (-2 ^ 70, 3), (5, 2 ^ 65)] do
    check ``ints #[toVal (a : Int), toVal (b : Int)] (ints a b)

def int8s (a b : Int8) : List Int × List Bool :=
  ([a + b, a - b, a * b, a / b, a % b, -a, a >>> b, a <<< b, a &&& b].map Int8.toInt, [a < b, a ≤ b, a == b])

#eval show Lean.CoreM Unit from do
  for (a, b) in [((0 : Int8), (0 : Int8)), (-128, -1), (-7, 2), (100, 100), (-1, 9)] do
    check ``int8s #[.uint .u8 a.toUInt8.toUInt64, .uint .u8 b.toUInt8.toUInt64] (int8s a b)

def floats (a b : Float) : List Float × List Bool × String :=
  ([a + b, a - b, a * b, a / b, -a], [a < b, a ≤ b, a == b, a.isNaN], a.toString)

#eval show Lean.CoreM Unit from do
  for (a, b) in [((1.5 : Float), (2.25 : Float)), (0, 0), (-1, 0), (1e300, 1e300)] do
    check ``floats #[toVal a, toVal b] (floats a b)

/-- Tasks, and a promise resolved after somebody starts waiting for it. -/
def tasks (n : Nat) : BaseIO (List Nat) := do
  let p ← IO.Promise.new (α := Nat)
  let a := Task.spawn fun _ => n * 2
  let b := a.map (· + 1)
  let c := b.bind fun x => Task.spawn fun _ => x * 10
  let d ← BaseIO.mapTask (fun x => do return x + p.result!.get) c
  let e ← BaseIO.bindTask c fun x => BaseIO.asTask (return x + 5)
  p.resolve 1000
  p.resolve 2000
  return [a.get, b.get, c.get, d.get, e.get]

#eval show Lean.CoreM Unit from do
  check ``tasks #[toVal 4, .unit] (← tasks 4)

def thunks (n : Nat) : Nat :=
  let t := Thunk.mk fun _ => n * n
  t.get + t.get

#eval check ``thunks #[toVal 9] (thunks 9)

structure Seen where
  found : Array Nat
  count : Nat

@[noinline] def look (a : Array Nat) (i : Nat) : Option Nat := a[i]?

/-- Looks in a table, and calls itself before it updates the table. -/
def visit (n : Nat) (s : Seen) : Seen :=
  match look s.found n with
  | some _ => s
  | none =>
    match n with
    | 0 => { s with found := s.found.push 0 }
    | k + 1 =>
      let s := visit k s
      { s with found := s.found.push n, count := s.count + 1 }

/-- Whether binding `x` may still hold a value at a call of function `f`. -/
partial def heldAtCall (x : Nat) (f : FnId) : Body → Bool
  | .bind (.fap g _) b => g == f || heldAtCall x f b
  | .bind _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => heldAtCall x f b
  | .drop y b => y != x && heldAtCall x f b
  | .join _ j b => heldAtCall x f j || heldAtCall x f b
  | .case _ alts d => alts.any (heldAtCall x f ·.2) || d.any (heldAtCall x f)
  | _ => false

/-- If `visit` kept its reference to the table, the function it calls would have to copy it. -/
def visited (n : Nat) : Array Nat × Nat := let s := visit n ⟨#[], 0⟩; (s.found, s.count)

#eval check ``visited #[toVal 6] (visited 6)

open Lean in
#eval show CoreM Unit from do
  let r ← ofExcept (FromIR.translate (← getEnv) ``visit)
  -- The bindings are the two parameters, an erased value, and the two fields.
  let some f := r.program[0]? | throwError "no program"
  for field in [3, 4] do
    if heldAtCall field 0 f.body then throwError "field {field} is shared during the call"
  -- The state itself is moved, but it is not dropped, so this must be noticed.
  unless heldAtCall 1 0 f.body do throwError "the call was not found"

@[extern "a_c_function"]
opaque unknown (n : Nat) : Nat

/-- Unsupported operations are reported by name, and trap only if reached. -/
def partly (n : Nat) : Nat := if n < 10 then n + 1 else unknown n

open Lean in
#eval show CoreM Unit from do
  let r ← ofExcept (FromIR.translate (← getEnv) ``partly)
  if r.missing.isEmpty then throwError "expected something to be missing"
  unless run r.program 0 #[toVal 3] == .success (toVal 4) do throwError "reached too early"
  match run r.program 0 #[toVal 30] with
  | .trap _ (.lang (.missing _)) => return
  | o => throwError "expected a trap, got {repr o}"

end LeanMachine.IRTest
