import Std.Data.HashMap

/-!
# Small programs to compare speed

Each is a function of its input, a number, so that it runs in three ways: with Lean's own
compiler, interpreted on the machine, and translated to Rust.
-/

namespace LeanMachine.Bench

def number (input : String) (default : Nat) : Nat := input.trimAscii.toNat?.getD default

/-- Calls and natural numbers. -/
def fibNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat n + fibNat (n + 1)

def fib (input : String) : String := toString (fibNat (number input 35))

/-- Fixed-width numbers in a loop. -/
def mixLoop : Nat → UInt64 → UInt64
  | 0, h => h
  | n + 1, h => mixLoop n ((h ^^^ (h >>> 27)) * 0x94d049bb133111eb + 1)

def mix (input : String) : String := toString (mixLoop (number input 200000000) 7)

/-- Arrays, read and updated in place. -/
def sieve (input : String) : String := Id.run do
  let n := number input 5000000
  let mut composite := Array.replicate (n + 1) false
  let mut count := 0
  for i in [2:n + 1] do
    unless composite[i]! do
      count := count + 1
      let mut j := i * i
      while j ≤ n do
        composite := composite.set! j true
        j := j + i
  return toString count

def randoms (n : Nat) : Array Nat := Id.run do
  let mut x : UInt64 := 88172645463325252
  let mut out := #[]
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push (x % 1000000007).toNat
  return out

/-- A function argument that the compiler may or may not specialize, and swaps. -/
def sort (input : String) : String :=
  let xs := (randoms (number input 1000000)).qsort (· < ·)
  toString (xs[0]!, xs[xs.size / 2]!, xs[xs.size - 1]!)

/-- Strings: built one character at a time, then searched, split and joined. -/
def strings (input : String) : String := Id.run do
  let n := number input 5000000
  let mut s := ""
  for i in [0:n] do
    s := s.push (if i % 7 == 6 then ' ' else if i % 31 == 0 then 'é' else Char.ofNat (97 + i % 26))
  let words := s.splitOn " "
  let long := words.filter (·.length > 5)
  let upper := "-".intercalate (long.map (·.capitalize))
  let vowels := upper.foldl (fun k c => if c ∈ ['a', 'e', 'i', 'o', 'u', 'é'] then k + 1 else k) 0
  return s!"{words.length} {long.length} {upper.length} {vowels} {upper.hash}"

inductive Tree where
  | leaf
  | node (l r : Tree)

def Tree.make : Nat → Tree
  | 0 => .leaf
  | n + 1 => .node (make n) (make n)

def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size + 1

/-- Objects: made, read and freed. -/
def trees (input : String) : String := Id.run do
  let mut total := 0
  for _ in [0:40] do total := total + (Tree.make (number input 18)).size
  return toString total

/-- A hash table, as the elaborator uses many. -/
def table (input : String) : String := Id.run do
  let n := number input 1000000
  let mut m : Std.HashMap Nat Nat := {}
  for x in randoms n do
    let k := x % 100003
    m := m.insert k (m.getD k 0 + x)
  let mut sum := 0
  for (k, v) in m do sum := (sum + k * v) % 1000000007
  return s!"{m.size} {sum}"

/-- A monad that is not specialized: closures. -/
@[noinline] def twice {m : Type → Type} [Monad m] (f : Nat → m Nat) (x : Nat) : m Nat := do f (← f x)

@[noinline] def steps {m : Type → Type} [Monad m] (f : Nat → m Nat) : Nat → Nat → m Nat
  | 0, x => return x
  | n + 1, x => do steps f n (← twice f x)

def closures (input : String) : String :=
  let f (x : Nat) : StateM Nat Nat := do modify (· + x % 3); return x + 1
  toString ((steps f (number input 3000000) 0).run 0)

/-- Tasks that wait for each other and for promises. Says in which order things happen, which is
the same on all machines, but not with Lean itself. So only the result is printed. -/
unsafe def tasksImpl (input : String) : String := unsafeBaseIO do
  let n := number input 50
  let late ← IO.Promise.new (α := Nat)
  let dropped ← do
    let p ← IO.Promise.new (α := Nat)
    pure p.result?
  -- Each waits for the one before it, from inside, so all are waiting at the same time.
  let gate ← IO.Promise.new (α := Nat)
  let mut last := gate.result!
  let mut all := #[]
  for i in [0:n] do
    let before := last
    last := Task.spawn fun _ => before.get + i
    all := all.push last
  let sum := (Task.spawn fun _ => all.foldl (fun s t => s + t.get) 0).map (· * 2)
  let more := sum.bind fun s => Task.spawn fun _ => s + (Task.spawn fun _ => fibNat 12).get
  let io ← BaseIO.mapTask (t := more) fun s => do
    late.resolve (s + 1)
    late.resolve 0
    return s + late.result!.get
  let nested ← BaseIO.bindTask io fun x => BaseIO.asTask (return x + 5)
  gate.resolve 1
  let none? := dropped.map (sync := true) (·.isNone)
  return s!"{last.get} {sum.get} {more.get} {io.get} {nested.get} {late.result?.get} {none?.get}"

@[implemented_by tasksImpl] opaque tasksAux (input : String) : String

def tasks (input : String) : String := tasksAux input

/-- Tasks that work at the same time, and all change the same references. -/
unsafe def refsImpl (input : String) : String := unsafeBaseIO do
  let n := number input 300
  let count ← IO.mkRef 0
  let seen ← IO.mkRef (∅ : Std.HashMap Nat Nat)
  let shared := Thunk.mk fun _ => fibNat 15
  let mut all := #[]
  for i in [0:n] do
    all := all.push (← BaseIO.asTask do
      let x := fibNat (15 + i % 10) + shared.get
      for j in [0:100] do
        count.modify (· + j)
        seen.modify fun m => m.insert (j % 10) (m.getD (j % 10) 0 + x)
      let p ← IO.Promise.new (α := Nat)
      let t ← BaseIO.mapTask (t := p.result?) fun r => return r.getD 1
      if i % 3 = 0 then p.resolve x
      return t)
  let mut sum := 0
  for t in all do sum := sum + t.get.get
  let mut total := 0
  for (k, v) in ← seen.get do total := total + (k + 1) * v
  return s!"{← count.get} {total} {sum}"

@[implemented_by refsImpl] opaque refsAux (input : String) : String

def refs (input : String) : String := refsAux input

/-- A task that waits for a promise that only it can resolve. -/
unsafe def stuckImpl (input : String) : String := unsafeBaseIO do
  let p ← IO.Promise.new (α := Nat)
  let t ← BaseIO.asTask do
    let n := p.result!.get
    p.resolve n
    return n
  return s!"{input}{t.get}"

@[implemented_by stuckImpl] opaque stuckAux (input : String) : String

def stuck (input : String) : String := stuckAux input

def all : List (String × (String → String)) :=
  [("fib", fib), ("mix", mix), ("sieve", sieve), ("sort", sort), ("strings", strings),
    ("trees", trees), ("table", table), ("closures", closures), ("tasks", tasks), ("refs", refs), ("stuck", stuck)]

end LeanMachine.Bench
