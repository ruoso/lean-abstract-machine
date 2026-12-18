
/-! Appended to the first part of `Init/Prelude.lean` by `tests/run.sh`. -/

set_option linter.missingDocs false

namespace Test

inductive Tree (α : Type u) where
  | leaf : Tree α
  | node (left : Tree α) (value : α) (right : Tree α) : Tree α

/-- Compiled to recursors by structural recursion. -/
def mirror {α : Type u} (t : Tree α) : Tree α :=
  match t with
  | .leaf => .leaf
  | .node l v r => .node (mirror r) v (mirror l)

theorem mirror_mirror {α : Type u} : (t : Tree α) → Eq (mirror (mirror t)) t
  | .leaf => rfl
  | .node l v r =>
    show Eq (Tree.node (mirror (mirror l)) v (mirror (mirror r))) (Tree.node l v r) from
    match mirror (mirror l), mirror_mirror l, mirror (mirror r), mirror_mirror r with
    | _, rfl, _, rfl => rfl

theorem swap (p q : Prop) : And p q → And q p
  | ⟨hp, hq⟩ => ⟨hq, hp⟩

theorem seven_le : LE.le 3 7 := of_decide_eq_true rfl

instance {α : Type u} : Inhabited (Tree α) := ⟨.leaf⟩

/-- Nested in `Tree`, so the kernel makes extra recursors. -/
inductive Rose (α : Type u) where
  | node (value : α) (children : Tree (Rose α)) : Rose α

mutual
inductive Even : Nat → Prop where
  | zero : Even .zero
  | succ {n : Nat} (h : Odd n) : Even (.succ n)
inductive Odd : Nat → Prop where
  | succ {n : Nat} (h : Even n) : Odd (.succ n)
end

theorem even_two : Even 2 := .succ (.succ .zero)

end Test
