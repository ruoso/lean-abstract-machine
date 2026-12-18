import LeanMachine.Core

/-!
# An executable runner

Runs a core program under a chosen schedule. For testing: it is built on `step`,
but nothing is proved about the runner itself yet.
-/

namespace LeanMachine.Core

inductive Outcome where
  | success (v : Val)
  | trap (t : TaskId) (e : Trap CoreTrap)
  /-- Every unfinished task is waiting. -/
  | deadlock
  | outOfFuel
  deriving Repr, BEq

/-- Given the number of steps taken and the known tasks, the order in which to
try them. Tasks it leaves out are not run, so it should only reorder. -/
abbrev Schedule := Nat → List TaskId → List TaskId

namespace Schedule

/-- Always prefer the oldest task. -/
def oldest : Schedule := fun _ ts => ts

/-- Always prefer the newest task. -/
def newest : Schedule := fun _ ts => ts.reverse

/-- Start from a different task at each step. -/
def rotate (seed : Nat := 0) : Schedule := fun n ts => ts.rotateLeft ((n * 7 + seed) % ts.length)

end Schedule

def unfinished {L : Lang} (s : State L) (t : LeanMachine.TaskId L.Key) : Bool :=
  match s.tasks t with
  | some (.running _) => true
  | _ => false

/-- Step the first task in the list that can step, reporting which it was. -/
def stepFirst {L : Lang} (s : State L) : List (LeanMachine.TaskId L.Key) → Option (LeanMachine.TaskId L.Key × StepResult L)
  | [] => none
  | t :: ts =>
    match step s t with
    | .idle => stepFirst s ts
    | r => some (t, r)

/-- Tasks that the next step of `t` might start. -/
def started {prog : Program} (s : State (lang prog)) (t : TaskId) : List TaskId :=
  match s.tasks t with
  | some (.running c) =>
    match act prog t c with
    | .spawn k _ _ => [t.child k]
    | .memo key _ => [.memo key]
    | _ => []
  | _ => []

def runFrom {prog : Program} (sched : Schedule) (fuel n : Nat) (known : List TaskId)
    (s : State (lang prog)) : Outcome :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match stepFirst s (sched n (known.filter (unfinished s))) with
    | some (t, .next s') =>
      let known := known ++ (started s t).filter (!known.contains ·)
      runFrom sched fuel (n + 1) known s'
    | some (t, .trap e) => .trap t e
    | _ =>
      if known.any (unfinished s) then .deadlock
      else match s.tasks .main with
        | some (.done v) => .success v
        | _ => .deadlock

def run (prog : Program) (f : FnId) (args : Array Val) (sched : Schedule := .oldest)
    (fuel : Nat := 5000) : Outcome :=
  runFrom sched fuel 0 [.main] (initial prog f args)

/-! ## Running one task at full speed

Building the state of every task at each step is slow. A program whose only
machine task is the main one needs none of that: `drive` just repeats `act`. -/

/-- Run the main task until it does something that involves other machine tasks, or
the fuel runs out. -/
def drive (prog : Program) : Nat → Cfg → Act
  | 0, c => .local c
  | fuel + 1, c =>
    match act prog .main c with
    | .local c => drive prog fuel c
    | a => a

/-- What `drive` does is a run of the machine. -/
theorem drive_steps (prog : Program) (fuel : Nat) (c c' : Cfg) (s : State (lang prog))
    (hs : s.tasks .main = some (.running c)) (h : drive prog fuel c = .local c') :
    Steps fuel s (s.setTask .main (.running c')) := by
  induction fuel generalizing c s with
  | zero =>
    simp only [drive, Action.local.injEq] at h
    subst h
    have : s.setTask .main (.running c) = s := by
      cases s with
      | mk tasks promises =>
        simp only [State.setTask, State.mk.injEq, and_true]
        funext x
        simp only [upd]
        split
        · next hx => rw [hx]; exact hs.symm
        · rfl
    rw [this]
    exact .refl s
  | succ n ih =>
    simp only [drive] at h
    split at h
    · next c₁ ha =>
      have hstep : step s .main = .next (s.setTask .main (.running c₁)) := by
        unfold step
        rw [hs]
        show perform s .main (act prog .main c) = _
        rw [ha]; rfl
      refine .head .main hstep ?_
      have := ih c₁ (s.setTask .main (.running c₁)) (by simp [State.setTask, upd]) h
      have e : ((s.setTask .main (.running c₁)).setTask .main (.running c')) =
          s.setTask .main (.running c') := by
        simp only [State.setTask, State.mk.injEq, and_true]
        funext x
        simp only [upd]
        split <;> rfl
      rwa [e] at this
    · next ha => exact absurd h (ha c')

end LeanMachine.Core
