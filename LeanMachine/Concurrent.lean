/-!
# The concurrent layer

Tasks, promises, the memo table and scheduling (spec section 4), generic in the language the
tasks run. A language only says which `Action` a task wants to perform next; it
never sees the global state.
-/

namespace LeanMachine

/-- A task is named by how it came to exist, so names do not depend on the schedule.
`root` is `none` for the main program and `some key` for the computation of a memo
key. `path` then leads to a descendant: `k :: p` is the `k`-th child of `p`. -/
structure TaskId (Key : Type) where
  root : Option Key
  path : List Nat
  deriving DecidableEq, Repr

namespace TaskId

variable {Key : Type}

/-- The task that runs the program. -/
def main : TaskId Key := ⟨none, []⟩

/-- The task that computes the value of a memo key. -/
def memo (key : Key) : TaskId Key := ⟨some key, []⟩

def child (t : TaskId Key) (k : Nat) : TaskId Key := ⟨t.root, k :: t.path⟩

end TaskId

/-- A promise is named by the task that created it and a per-task counter. -/
abbrev PromiseId (Key : Type) := TaskId Key × Nat

/-- What a running task asks of the machine. -/
inductive Action (Cfg Val Err Key : Type) where
  /-- A step that involves only the task itself. -/
  | local (c : Cfg)
  | finish (v : Val)
  | trap (e : Err)
  /-- Start child number `k` in configuration `child`, then continue as `c`. -/
  | spawn (k : Nat) (child c : Cfg)
  /-- Create this task's promise number `k`, then continue as `c`. -/
  | newPromise (k : Nat) (c : Cfg)
  | resolve (p : PromiseId Key) (v : Val) (c : Cfg)
  | awaitPromise (p : PromiseId Key) (k : Val → Cfg)
  | awaitTask (t : TaskId Key) (k : Val → Cfg)
  /-- Wait for the value of a memo key, starting its computation if nobody has. -/
  | memo (key : Key) (k : Val → Cfg)

/-- A task language: the next action of each configuration. -/
structure Lang where
  Cfg : Type
  Val : Type
  Err : Type
  Key : Type
  [decKey : DecidableEq Key]
  act : TaskId Key → Cfg → Action Cfg Val Err Key
  /-- Where the computation of a memo key starts. It is given the key and nothing
  else, so it cannot depend on which task asked, or when. -/
  memoCfg : Key → Cfg

instance (L : Lang) : DecidableEq L.Key := L.decKey

inductive Task (L : Lang) where
  | running (c : L.Cfg)
  | done (v : L.Val)

/-- `promises p` is `none` if `p` was never created, `some none` if it is
unresolved, and `some (some v)` once resolved. -/
structure State (L : Lang) where
  tasks : TaskId L.Key → Option (Task L)
  promises : PromiseId L.Key → Option (Option L.Val)

/-- Functional update. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

inductive Trap (Err : Type) where
  | lang (e : Err)
  /-- A promise was resolved twice. -/
  | doubleResolve
  /-- A task reused a child or promise number: a fault in the language. -/
  | nameClash
  deriving Repr, BEq

inductive StepResult (L : Lang) where
  | next (s : State L)
  | trap (e : Trap L.Err)
  /-- The task cannot step now: it is absent, finished, or waiting. -/
  | idle

variable {L : Lang}

def State.setTask (s : State L) (t : TaskId L.Key) (x : Task L) : State L :=
  { s with tasks := upd s.tasks t (some x) }

def State.setPromise (s : State L) (p : PromiseId L.Key) (x : Option L.Val) : State L :=
  { s with promises := upd s.promises p (some x) }

/-- Perform action `a` on behalf of task `t`. -/
def perform (s : State L) (t : TaskId L.Key) : Action L.Cfg L.Val L.Err L.Key → StepResult L
  | .local c => .next (s.setTask t (.running c))
  | .finish v => .next (s.setTask t (.done v))
  | .trap e => .trap (.lang e)
  | .spawn k child c =>
    match s.tasks (t.child k) with
    | none => .next ((s.setTask (t.child k) (.running child)).setTask t (.running c))
    | some _ => .trap .nameClash
  | .newPromise k c =>
    match s.promises (t, k) with
    | none => .next ((s.setPromise (t, k) none).setTask t (.running c))
    | some _ => .trap .nameClash
  | .resolve p v c =>
    match s.promises p with
    | none => .idle
    | some none => .next ((s.setPromise p (some v)).setTask t (.running c))
    | some (some _) => .trap .doubleResolve
  | .awaitPromise p k =>
    match s.promises p with
    | some (some v) => .next (s.setTask t (.running (k v)))
    | _ => .idle
  | .awaitTask u k =>
    match s.tasks u with
    | some (.done v) => .next (s.setTask t (.running (k v)))
    | _ => .idle
  | .memo key k =>
    match s.tasks (.memo key) with
    | some (.done v) => .next (s.setTask t (.running (k v)))
    | some (.running _) => .idle
    -- `t` itself does not move: it starts the computation, then waits like anyone else.
    | none => .next (s.setTask (.memo key) (.running (L.memoCfg key)))

/-- Let task `t` take one step. Total: every state has a defined result. -/
def step (s : State L) (t : TaskId L.Key) : StepResult L :=
  match s.tasks t with
  | some (.running c) => perform s t (L.act t c)
  | _ => .idle

/-- `Steps n s s'`: some schedule goes from `s` to `s'` in `n` steps. -/
inductive Steps : Nat → State L → State L → Prop where
  | refl (s) : Steps 0 s s
  | head {n s s₁ s₂} (t : TaskId L.Key) : step s t = .next s₁ → Steps n s₁ s₂ → Steps (n + 1) s s₂

/-- No task can step. The run has then succeeded or deadlocked. -/
def Stuck (s : State L) : Prop := ∀ t, step s t = .idle

/-- A run has succeeded when *every* task has finished, not just the root. -/
def Final (s : State L) : Prop := ∀ t c, s.tasks t ≠ some (.running c)

/-- The state in which only the root task exists. -/
def State.init (c : L.Cfg) : State L where
  tasks := fun t => if t = .main then some (.running c) else none
  promises := fun _ => none

end LeanMachine
