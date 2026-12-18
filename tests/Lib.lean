/-! A module that is not part of the machine's program, so its code is interpreted. -/

def addLimit (n limit : Nat) : Nat := n + limit

initialize limit : Nat ← do
  let r ← IO.mkRef 40
  r.modify (· + 2)
  r.get

syntax "limited " num : term
macro_rules | `(limited $n) => return Lean.Syntax.mkNatLit (addLimit n.getNat limit)

macro "by_lib" : tactic => `(tactic| (intro n; induction n <;> simp_all))
