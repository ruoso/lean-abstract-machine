import LeanMachine.Concurrent

/-!
# Guarantees of the concurrent layer

These hold for every task language, so they survive any extension of the
instruction set that still fits `Action`.
-/

namespace LeanMachine

variable {L : Lang}

theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by simp [upd, h]

theorem upd_comm {α β : Type} [DecidableEq α] (f : α → β) {a a' : α} (b b' : β) (h : a ≠ a') :
    upd (upd f a b) a' b' = upd (upd f a' b') a b := by
  funext x; simp only [upd]; split <;> split <;> simp_all

theorem TaskId.child_inj {Key : Type} {t u : TaskId Key} {j k : Nat} :
    t.child j = u.child k ↔ t = u ∧ j = k := by
  cases t; cases u; simp [child, and_assoc, and_comm]

theorem TaskId.child_ne_memo {Key : Type} {t : TaskId Key} {k : Nat} {key : Key} :
    t.child k ≠ memo key := by simp [child, memo]

theorem TaskId.memo_inj {Key : Type} {a b : Key} :
    (memo a : TaskId Key) = memo b ↔ a = b := by simp [memo]

/-- How a successful step of `t` may change the state, as seen by others. -/
structure Frame (s s' : State L) (t : TaskId L.Key) : Prop where
  /-- Other tasks that exist are untouched. -/
  tasks : ∀ u x, u ≠ t → s.tasks u = some x → s'.tasks u = some x
  /-- A resolved promise never changes. -/
  resolved : ∀ p v, s.promises p = some (some v) → s'.promises p = some (some v)
  /-- A created promise stays created. -/
  created : ∀ p, s.promises p ≠ none → s'.promises p ≠ none

theorem step_frame {s s' : State L} {t : TaskId L.Key} (h : step s t = .next s') : Frame s s' t := by
  unfold step at h
  split at h
  case h_2 => cases h
  case h_1 c hc =>
    cases ha : L.act t c <;> simp only [ha, perform] at h <;> (try split at h) <;>
      first
      | (cases h; done)
      | (cases h
         constructor <;> intros <;>
           simp only [State.setTask, State.setPromise, upd] at * <;>
           (repeat' split) <;> simp_all)

/-- A task that traps will still trap after any other task steps. -/
theorem trap_stable {s s' : State L} {t u : TaskId L.Key} {e : Trap L.Err} (hne : t ≠ u)
    (hu : step s u = .trap e) (ht : step s t = .next s') : step s' u = .trap e := by
  have fr := step_frame ht
  unfold step at hu ⊢
  split at hu
  case h_2 => cases hu
  case h_1 c hc =>
    rw [fr.tasks u _ (Ne.symm hne) hc]
    dsimp only
    cases ha : L.act u c <;> simp only [ha, perform] at hu ⊢ <;> try (cases hu; done)
    case trap => exact hu
    case spawn k child c' =>
      split at hu
      · cases hu
      · rename_i x hx
        by_cases hk : u.child k = t
        · subst hk
          have : s'.tasks (u.child k) ≠ none := by
            unfold step at ht
            split at ht
            case h_2 => cases ht
            case h_1 d hd =>
              cases hb : L.act (u.child k) d <;> simp only [hb, perform] at ht <;>
                (try split at ht) <;>
                first
                | (cases ht; done)
                | (cases ht; simp only [State.setTask, State.setPromise, upd]; split <;> simp_all)
          split
          · contradiction
          · exact hu
        · rw [fr.tasks _ _ hk hx]; exact hu
    case newPromise k c' =>
      split at hu
      · cases hu
      · rename_i x hx
        have := fr.created (u, k) (by simp [hx])
        split
        · contradiction
        · exact hu
    case resolve p v c' =>
      split at hu <;> try (cases hu; done)
      rename_i w hw
      rw [fr.resolved p w hw]; exact hu
    case awaitPromise => split at hu <;> cases hu
    case awaitTask => split at hu <;> cases hu
    case memo => split at hu <;> cases hu

private theorem state_eq {T T' : TaskId L.Key → Option (Task L)} {P P' : PromiseId L.Key → Option (Option L.Val)}
    (hT : ∀ x, T x = T' x) (hP : ∀ x, P x = P' x) :
    StepResult.next (State.mk T P) = .next (State.mk T' P') := by
  rw [funext hT, funext hP]

private theorem common_next {A B : StepResult L} {e : Trap L.Err} {Q : Prop}
    (h : (A = B ∧ ∃ s₃, A = .next s₃) ∨ A = .trap e ∨ Q) :
    (∃ s₃, A = .next s₃ ∧ B = .next s₃) ∨ A = .trap e ∨ Q :=
  h.imp_left fun ⟨hab, s₃, hs⟩ => ⟨s₃, hs, hab ▸ hs⟩

set_option maxHeartbeats 2000000 in
/-- Steps of different tasks commute, with two exceptions:
* both resolve the same promise, and whichever comes second traps;
* both start the computation of the same memo key, and either step alone has the
  effect of both. -/
theorem diamond {s s₁ s₂ : State L} {t u : TaskId L.Key} (hne : t ≠ u)
    (ht : step s t = .next s₁) (hu : step s u = .next s₂) :
    (∃ s₃, step s₁ u = .next s₃ ∧ step s₂ t = .next s₃) ∨
      step s₁ u = .trap .doubleResolve ∨ s₁ = s₂ := by
  have ft := step_frame ht
  have fu := step_frame hu
  unfold step at ht hu
  split at ht
  case h_2 => cases ht
  case h_1 c hc =>
  split at hu
  case h_2 => cases hu
  case h_1 d hd =>
  have hc' := fu.tasks t _ hne hc
  have hd' := ft.tasks u _ (Ne.symm hne) hd
  unfold step
  rw [hc', hd']
  dsimp only
  cases ha : L.act t c <;> simp only [ha, perform] at ht ⊢ <;> (try split at ht) <;>
    (try (cases ht; done)) <;> cases ht <;>
    cases hb : L.act u d <;> simp only [hb, perform] at hu ⊢ <;> (try split at hu) <;>
    (try (cases hu; done)) <;> cases hu <;>
    clear ft fu hc' hd' <;>
    simp only [State.setTask, State.setPromise] <;>
    refine common_next ?_ <;>
    (repeat' split) <;>
    first
    | exact .inr (.inl rfl)
    | (refine .inl ⟨state_eq (fun x => ?_) (fun x => ?_), _, rfl⟩ <;>
        grind [upd, TaskId.child_inj, TaskId.child_ne_memo, TaskId.memo_inj])
    | (refine .inr (.inr (StepResult.next.inj (state_eq (fun x => ?_) (fun x => ?_)))) <;>
        grind [upd, TaskId.child_inj, TaskId.child_ne_memo, TaskId.memo_inj])
    | (exfalso; grind [upd, TaskId.child_inj, TaskId.child_ne_memo, TaskId.memo_inj])

theorem Final.stuck {s : State L} (h : Final s) : Stuck s := by
  intro t
  unfold step
  split
  · rename_i c hc; exact absurd hc (h t c)
  · rfl

/-- If some schedule gets stuck without a trap, no task can trap along the way. -/
theorem no_trap {n : Nat} {s f : State L} (h : Steps n s f) (hf : Stuck f)
    (u : TaskId L.Key) (e : Trap L.Err) : step s u ≠ .trap e := by
  induction h with
  | refl s => simp [hf u]
  | @head n s s₁ s₂ t ht _ ih =>
    intro hu
    by_cases htu : t = u
    · subst htu; rw [ht] at hu; cases hu
    · exact ih hf (trap_stable htu hu ht)

/-- If some schedule gets stuck after `n` steps, then after any first step the same
state is still reachable, in exactly one step fewer. -/
theorem steps_after {n : Nat} {s f : State L} (h : Steps n s f) (hf : Stuck f)
    {u : TaskId L.Key} {s' : State L} (hu : step s u = .next s') :
    ∃ m, n = m + 1 ∧ Steps m s' f := by
  induction h generalizing s' with
  | refl s => rw [hf u] at hu; cases hu
  | @head n s s₁ s₂ t ht hrest ih =>
    by_cases htu : t = u
    · subst htu; rw [ht] at hu; cases hu; exact ⟨n, rfl, hrest⟩
    · rcases diamond htu ht hu with ⟨s₃, h₁, h₂⟩ | he | rfl
      · obtain ⟨m, rfl, hm⟩ := ih hf h₁
        exact ⟨m + 1, rfl, .head t h₂ hm⟩
      · exact absurd he (no_trap hrest hf u _)
      · exact ⟨n, rfl, hrest⟩

/-- **Schedule independence.** If some schedule succeeds or deadlocks after `n`
steps, then every partial run from the same state, under any schedule, has taken
`m ≤ n` steps and can be completed, in exactly `n - m` more, to the same state. -/
theorem schedule_independence {n m : Nat} {s f s' : State L}
    (h : Steps n s f) (hf : Stuck f) (h' : Steps m s s') :
    m ≤ n ∧ Steps (n - m) s' f := by
  induction h' generalizing n with
  | refl s => exact ⟨Nat.zero_le _, h⟩
  | @head m s s₁ s₂ t ht _ ih =>
    obtain ⟨k, rfl, hk⟩ := steps_after h hf ht
    obtain ⟨hle, hs⟩ := ih hk
    exact ⟨Nat.succ_le_succ hle, by simpa [Nat.add_sub_add_right] using hs⟩

/-- All runs that succeed or deadlock end in the same state after the same number of
steps. In particular, a program cannot succeed under one schedule and deadlock
under another. -/
theorem stuck_unique {n m : Nat} {s f f' : State L}
    (h : Steps n s f) (hf : Stuck f) (h' : Steps m s f') (hf' : Stuck f') :
    f = f' ∧ n = m := by
  obtain ⟨hle, hs⟩ := schedule_independence h hf h'
  generalize hk : n - m = k at hs
  cases hs with
  | refl => exact ⟨rfl, by omega⟩
  | head t ht _ => rw [hf' t] at ht; cases ht

/-- If some schedule succeeds or deadlocks, no schedule ever reaches a trap. -/
theorem no_reachable_trap {n m : Nat} {s f s' : State L}
    (h : Steps n s f) (hf : Stuck f) (h' : Steps m s s') (u : TaskId L.Key) (e : Trap L.Err) :
    step s' u ≠ .trap e :=
  no_trap (schedule_independence h hf h').2 hf u e

end LeanMachine
