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

def run (prog : Program) (f : FnId) (args : List Val) (sched : Schedule := .oldest)
    (fuel : Nat := 5000) : Outcome :=
  runFrom sched fuel 0 [.main] (initial prog f args)

end LeanMachine.Core
