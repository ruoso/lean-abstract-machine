import LeanMachine.FromIR
import LeanMachine.Run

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
instance : ToVal UInt8 := ⟨fun n => .uint .u8 n.toNat⟩
instance : ToVal UInt64 := ⟨fun n => .uint .u64 n.toNat⟩
instance [ToVal α] [ToVal β] : ToVal (α × β) := ⟨fun (a, b) => .ctor 0 [toVal a, toVal b]⟩
instance [ToVal α] : ToVal (Option α) := ⟨fun
  | none => .ctor 0 []
  | some a => .ctor 1 [toVal a]⟩
instance [ToVal α] : ToVal (List α) := ⟨fun l => l.foldr (fun a v => .ctor 1 [toVal a, v]) (.ctor 0 [])⟩

/-- Run `f` on the machine and compare with `expected`. Nothing may be left untranslated. -/
def check [ToVal α] (f : Lean.Name) (args : List Val) (expected : α) : Lean.CoreM Unit := do
  let r ← Lean.ofExcept (FromIR.translate (← Lean.getEnv) f)
  unless r.missing.isEmpty do throwError "not translated: {r.missing}"
  let got := run r.program 0 args (fuel := 10000000)
  unless got == .success (toVal expected) do
    throwError "{f}: expected {repr (toVal expected)}, got {repr got}"

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval check ``fib [toVal 0] (fib 0)
#eval check ``fib [toVal 1] (fib 1)
#eval check ``fib [toVal 20] (fib 20)

def fibIf (n : Nat) : Nat := if n < 2 then n else fibIf (n - 1) + fibIf (n - 2)

#eval check ``fibIf [toVal 15] (fibIf 15)

/-- Fixed-width arithmetic that wraps around. -/
def mix (seed : UInt64) : Nat → UInt64
  | 0 => seed
  | n + 1 => mix (seed * 6364136223846793005 + 1442695040888963407) n

#eval check ``mix [toVal (7 : UInt64), toVal 50] (mix 7 50)
#eval check ``mix [toVal (0 : UInt64), toVal 0] (mix 0 0)

def wrap (a b : UInt8) : UInt8 × Bool := (a - b, a < b)

#eval check ``wrap [toVal (3 : UInt8), toVal (5 : UInt8)] (wrap 3 5)
#eval check ``wrap [toVal (5 : UInt8), toVal (3 : UInt8)] (wrap 5 3)

/-- The compiler gives this a join point, and updates cells in place when it can. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

#eval check ``sort [toVal [5, 3, 9, 1, 5, 0, 7]] (sort [5, 3, 9, 1, 5, 0, 7])
#eval check ``sort [toVal ([] : List Nat)] (sort [])

def joined (a b : Nat) (o : Option Nat) : Nat :=
  let x := match o with
    | some v => if v < a then v else a
    | none => b
  x * x + a

#eval check ``joined [toVal 5, toVal 7, toVal (some 3)] (joined 5 7 (some 3))
#eval check ``joined [toVal 5, toVal 7, toVal (some 9)] (joined 5 7 (some 9))
#eval check ``joined [toVal 5, toVal 7, toVal (none : Option Nat)] (joined 5 7 none)

/-- Closures: one captures a variable, one is a primitive passed as a function. -/
@[noinline] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
@[noinline] def fold (f : Nat → Nat → Nat) (z : Nat) (xs : List Nat) : Nat := xs.foldl f z
def closures (a b : Nat) : Nat := fold Nat.add (twice (fun x => x * a + b) 1) [a, b, 10]

#eval check ``closures [toVal 3, toVal 4] (closures 3 4)

/-- `Bool`s stored in a list go through a boxed version of the predicate. -/
@[noinline] def mapBool (f : Nat → Bool) (xs : List Nat) : List Bool := xs.map f
def flags (k : Nat) (xs : List Nat) : List Bool := mapBool (fun x => decide (x % k = 0)) xs

#eval check ``flags [toVal 3, toVal [0, 1, 2, 3, 6]] (flags 3 [0, 1, 2, 3, 6])

/-- Unsupported operations are reported by name, and trap only if reached. -/
def partly (n : Nat) : Nat := if n < 10 then n + 1 else (toString n).length

open Lean in
#eval show CoreM Unit from do
  let r ← ofExcept (FromIR.translate (← getEnv) ``partly)
  if r.missing.isEmpty then throwError "expected something to be missing"
  unless run r.program 0 [toVal 3] == .success (toVal (partly 3)) do throwError "reached too early"
  match run r.program 0 [toVal 30] with
  | .trap _ (.lang (.missing _)) => return
  | o => throwError "expected a trap, got {repr o}"

end LeanMachine.IRTest
