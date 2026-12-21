-- A file that imports all of Lean, and uses its API for a command and a term of its own.

import Lean

open Lean Elab Command Term Meta

/-- A command that the file defines with Lean's API, and then uses. -/
elab "#count_consts " id:ident : command => do
  let env ← getEnv
  let n : Nat := env.constants.fold (fun n c _ => if id.getId.isPrefixOf c then n + 1 else n) 0
  logInfo m!"{n} constants under {id.getId}"

#count_consts Nat.succ_le

/-- A term elaborator. -/
elab "answer!" : term => return mkNatLit 42

theorem answer : answer! = 42 := rfl

def double (n : Nat) : Nat := n + n

theorem double_mono : ∀ a b, a ≤ b → double a ≤ double b := by
  intro a b h; unfold double; omega
