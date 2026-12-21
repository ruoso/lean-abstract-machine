theorem two : 1 + 1 = 2 := rfl

theorem swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1

def double : List Nat → List Nat
  | [] => []
  | x :: xs => 2 * x :: double xs

theorem double_length (xs : List Nat) : (double xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [double, ih]

syntax "seven" : term
macro_rules | `(seven) => `(7)
theorem useSeven : seven = 3 + 4 := rfl

notation:65 a:66 " +++ " b:66 => a ++ b ++ a
example : ([1] +++ [2]) = [1, 2, 1] := rfl

macro "close_it" : tactic => `(tactic| first | rfl | assumption | omega)
theorem byMacro (a b : Nat) (h : a < b) : a ≤ b := by close_it

/-- A macro that computes while the file is compiled. -/
macro "count_to" n:num : term => do
  let mut s := 0
  for i in [0:n.getNat + 1] do s := s + i
  return Lean.Syntax.mkNumLit (toString s)
theorem counted : count_to 10 = 55 := rfl

/-- Interpreted code with a loop, a structure, a string and a closure. -/
structure Tally where
  seen : Nat := 0
  text : String := ""

def Tally.add (t : Tally) (s : String) : Tally :=
  { t with seen := t.seen + 1, text := t.text ++ s }

macro "tally" xs:str* : term => do
  let t := xs.foldl (fun t x => t.add x.getString) ({} : Tally)
  let big := t.seen > 2 && t.text.any (· == 'c')
  return Lean.Syntax.mkNatLit (if big then t.text.length else 0)
theorem tallied : tally "ab" "cd" "é" = 5 := rfl

/-- The kernel has to reject the first attempt. -/
theorem fallBack (h : 2 + 2 = 5) : 2 + 2 = 5 := by first | decide +kernel | exact h
theorem byKernel : 2 ^ 20 % 7 = 4 := by decide +kernel
