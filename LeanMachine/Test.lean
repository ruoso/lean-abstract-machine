import LeanMachine.Determinism
import LeanMachine.Run

/-! # Tests, checked by `lake build` -/

namespace LeanMachine.Core.Test

def schedules : List Schedule := [.oldest, .newest, .rotate, .rotate 3]

def nat (n : Nat) : Expr := .lit (.nat n)
def lit (v : Val) : Expr := .lit v

/-! The programs below count bindings from the most recent, which is easier to write.
These functions convert to the machine's numbering. -/

def flip (depth i : Nat) : Nat := if i < depth then depth - 1 - i else 1000

def flipVar (d : Nat) (x : Var) : Var := { x with i := flip d x.i }

def flipExpr (d : Nat) : Expr → Expr
  | .ctor t xs s => .ctor t (xs.map (flipVar d)) s
  | .proj i x => .proj i (flipVar d x)
  | .prim p xs => .prim p (xs.map (flipVar d))
  | .fap f xs => .fap f (xs.map (flipVar d))
  | .pap f xs => .pap f (xs.map (flipVar d))
  | .ap x ys => .ap (flipVar d x) (ys.map (flipVar d))
  | .sys op xs => .sys op (xs.map (flipVar d))
  | .force x => .force (flipVar d x)
  | .wait x => .wait (flipVar d x)
  | .spawn x => .spawn (flipVar d x)
  | .resolve p x => .resolve (flipVar d p) (flipVar d x)
  | .await x => .await (flipVar d x)
  | .memo x => .memo (flipVar d x)
  | e => e

partial def flipBody (d : Nat) : Body → Body
  | .ret x => .ret (flipVar d x)
  | .bind e b => .bind (flipExpr d e) (flipBody (d + 1) b)
  | .join n jp b => .join n (flipBody (d + n) jp) (flipBody d b)
  | .jmp j ys => .jmp j (ys.map (flipVar d))
  | .case x alts dflt => .case (flip d x) (alts.map fun (t, b) => (t, flipBody d b)) (dflt.map (flipBody d))
  | b => b

def run (prog : List Fn) (f : FnId) (args : Array Val) (sched : Schedule := .oldest)
    (fuel : Nat := 5000) : Outcome :=
  Core.run (prog.map fun f => { f with body := flipBody f.arity f.body }).toArray f args sched fuel

/-- All schedules give this outcome. -/
def always (prog : List Fn) (args : Array Val) (o : Outcome) : Bool :=
  schedules.all fun s => run prog 0 args s == o

/-- All schedules trap with `e`, in whichever task. -/
def alwaysTraps (prog : List Fn) (e : Trap CoreTrap) : Bool :=
  schedules.all fun s => match run prog 0 #[.unit] s with
    | .trap _ e' => e' == e
    | _ => false

/-- A main function of one ignored argument, from a list of bindings; returns the last. -/
def main (es : List Expr) : Fn := ⟨1, es.foldr .bind (.ret 0)⟩

/-! ## Sequential core -/

/-- `fib n = if n < 2 then n else fib (n - 1) + fib (n - 2)` -/
def fib : List Fn := [⟨1,
  .bind (nat 2) <| .bind (.prim (.natCmp .lt) #[1, 0]) <| .case 0
    [(1, .ret 2)]
    (some <| .bind (nat 1) <| .bind (.prim (.natBin .sub) #[3, 0]) <| .bind (.fap 0 #[0]) <|
      .bind (.prim (.natBin .sub) #[5, 4]) <| .bind (.fap 0 #[0]) <| .bind (.prim (.natBin .add) #[2, 0]) <| .ret 0)⟩]

#guard run fib 0 #[.nat 10] == .success (.nat 55)
#guard run fib 0 #[.nat 10] (fuel := 10) == .outOfFuel
#guard run fib 0 #[.str "3"] == .trap .main (.lang .notNat)
-- Lean uses one tagged word for 0 and for a constructor without fields.
#guard run fib 0 #[.unit] == .success .unit

/-- Function 1 is `a - b`; function 2 returns function 1 as a closure. -/
def closures (es : List Expr) : List Fn :=
  [main es, ⟨2, .bind (.prim (.natBin .sub) #[1, 0]) (.ret 0)⟩, ⟨1, .bind (.pap 1 #[]) (.ret 0)⟩]

-- One argument at a time, then too many at once.
#guard always (closures [nat 9, .pap 1 #[0], nat 4, .ap 1 #[0]]) #[.unit] (.success (.nat 5))
#guard always (closures [.pap 2 #[], nat 9, nat 4, .ap 2 #[0, 1, 0]]) #[.unit] (.success (.nat 5))
#guard alwaysTraps (closures [nat 9, .fap 1 #[0]]) (.lang .arityMismatch)
#guard alwaysTraps (closures [nat 9, .ap 0 #[0]]) (.lang .notClosure)

#guard always [main [nat 7, .ctor 3 #[0], .proj 0 0]] #[.unit] (.success (.nat 7))
#guard alwaysTraps [main [nat 7, .ctor 3 #[0], .proj 1 0]] (.lang .fieldOutOfRange)
#guard alwaysTraps [main [nat 7, .proj 0 0]] (.lang .notCtor)
#guard alwaysTraps [main [.prim (.natBin .add) #[4, 4]]] (.lang .unboundVar)
#guard alwaysTraps [⟨1, .unreachable⟩] (.lang .unreachable)

-- A join point sees the bindings from where it was declared, plus its parameters.
#guard run [⟨1, .bind (nat 10) <| .join 1 (.bind (.prim (.natBin .sub) #[1, 0]) (.ret 0)) <|
  .bind (nat 99) <| .bind (nat 4) <| .jmp 0 #[0]⟩] 0 #[.unit] == .success (.nat 6)
#guard alwaysTraps [⟨1, .jmp 0 #[]⟩] (.lang .unknownJoin)
#guard alwaysTraps [⟨1, .missing "lean_io_process_spawn"⟩] (.lang (.missing "lean_io_process_spawn"))

#guard always [main [lit (.ofNat .u8 300), lit (.uint .u8 250), .prim (.uintBin .u8 .sub) #[1, 0]]] #[.unit]
  (.success (.uint .u8 50))

-- A panic continues with the default value.
#guard always [main [nat 5, lit (.str "oops"), .sys .panic #[1, 0]]] #[.unit] (.success (.nat 5))

-- Where Lean relies on a proof that an index is in range, the machine checks.
#guard alwaysTraps [main [nat 0, .prim .arrEmpty #[0], .prim (.arrGet none) #[0, 1]]] (.lang .outOfRange)
#guard alwaysTraps [main [lit (.str "é"), nat 2, .prim .strGetFast #[1, 0]]] (.lang .outOfRange)
#guard alwaysTraps [main [lit (.str "é"), nat 1, .prim .strExtractFast #[1, 0, 0]]] (.lang .outOfRange)
#guard alwaysTraps [main [lit (.str "a"), lit (.uint .u32 0xD800), .prim .strPush #[1, 0]]] (.lang .notChar)
#guard alwaysTraps [main [lit (.str "a"), .prim .strAppend #[0, 1]]] (.lang .notString)

/-! ## References -/

#guard always [main [nat 1, .sys .mkRef #[0], nat 2, .sys .setRef #[1, 0], .sys .getRef #[2]]] #[.unit]
  (.success (.nat 2))

-- A child reads a reference it was given by its parent.
#guard alwaysTraps
  [main [nat 1, .sys .mkRef #[0], .pap 1 #[0], .spawn 0, .await 0], ⟨2, .bind (.sys .getRef #[1]) (.ret 0)⟩]
  (.lang .foreignRef)

/-! ## Tasks and promises -/

-- Two children, awaited in the opposite order to their creation.
#guard always
  [main [nat 8, .pap 1 #[0], .spawn 0, nat 5, .pap 1 #[0], .spawn 0, .await 0, .await 4,
    .prim (.natBin .sub) #[0, 1]],
   ⟨2, .ret 1⟩] #[.unit] (.success (.nat 3))

-- A child waits for a promise that its parent resolves after starting it.
#guard always
  [main [.newPromise, .pap 1 #[0], .spawn 0, nat 6, .resolve 3 0, .await 2],
   ⟨2, .bind (.await 1) (.ret 0)⟩] #[.unit] (.success (.nat 6))

-- Parent and child race to resolve one promise.
#guard alwaysTraps
  [main [.newPromise, .pap 1 #[0], .spawn 0, nat 6, .resolve 3 0],
   ⟨2, .bind (nat 7) <| .bind (.resolve 2 0) (.ret 0)⟩] .doubleResolve

-- A child that traps fails the run even though nobody waits for it.
#guard alwaysTraps [main [.pap 1 #[], .spawn 0], ⟨1, .unreachable⟩] (.lang .unreachable)

#guard always [main [.newPromise, .await 0]] #[.unit] .deadlock

/-! ## Memo table -/

-- Two children and the parent ask for `1 + 2`, each with its own closure.
#guard always
  [main [.pap 1 #[], .spawn 0, .pap 1 #[], .spawn 0, .pap 2 #[], .memo 0, .await 4, .await 3,
    .prim (.natBin .add) #[1, 0], .prim (.natBin .add) #[0, 3]],
   ⟨1, .bind (.pap 2 #[]) <| .bind (.memo 0) (.ret 0)⟩,
   ⟨1, .bind (nat 1) <| .bind (nat 2) <| .bind (.prim (.natBin .add) #[0, 1]) (.ret 0)⟩]
  #[.unit] (.success (.nat 9))

/-- `fib n`, computing each smaller value once. The recursion goes through the memo
table, so different tasks share the work. -/
def memoFib : List Fn := [⟨2,
  .bind (nat 2) <| .bind (.prim (.natCmp .lt) #[2, 0]) <| .case 0
    [(1, .ret 3)]
    (some <| .bind (nat 1) <| .bind (.prim (.natBin .sub) #[4, 0]) <| .bind (.pap 0 #[0]) <| .bind (.memo 0) <|
      .bind (.prim (.natBin .sub) #[7, 5]) <| .bind (.pap 0 #[0]) <| .bind (.memo 0) <|
      .bind (.prim (.natBin .add) #[3, 0]) <| .ret 0)⟩]

-- Without sharing this would take millions of steps; the default limit is 5000.
#guard always memoFib #[.nat 30, .unit] (.success (.nat 832040))

-- A key that needs itself, and two keys that need each other, started from both ends.
#guard always [main [.pap 1 #[], .memo 0], ⟨1, .bind (.pap 1 #[]) <| .bind (.memo 0) (.ret 0)⟩]
  #[.unit] .deadlock
#guard always
  [main [.pap 3 #[], .spawn 0, .pap 1 #[], .memo 0],
   ⟨1, .bind (.pap 2 #[]) <| .bind (.memo 0) (.ret 0)⟩,
   ⟨1, .bind (.pap 1 #[]) <| .bind (.memo 0) (.ret 0)⟩,
   ⟨1, .bind (.pap 2 #[]) <| .bind (.memo 0) (.ret 0)⟩] #[.unit] .deadlock

-- A computation that captures a reference is not a key.
#guard alwaysTraps [main [nat 1, .sys .mkRef #[0], .pap 1 #[0], .memo 0], ⟨2, .ret 0⟩] (.lang .notData)

-- A key's value may contain a reference, but nobody else can use it.
#guard alwaysTraps
  [main [.pap 1 #[], .memo 0, .sys .getRef #[0]], ⟨1, .bind (nat 1) <| .bind (.sys .mkRef #[0]) (.ret 0)⟩]
  (.lang .foreignRef)

/-! ## The theorems rest only on Lean's standard axioms -/

/-- info: 'LeanMachine.schedule_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule_independence

/-- info: 'LeanMachine.stuck_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stuck_unique

/-- info: 'LeanMachine.no_reachable_trap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_reachable_trap

end LeanMachine.Core.Test
