import LeanMachine.Load
import LeanMachine.Check
import LeanMachine.Olean
import LeanMachine.Image
import LeanMachine.ToRust
import LeanMachine.Bench
import LeanMachine.Build
import LeanMachine.KernelTest
import LeanMachine.AsLean

/-!
# The runner

`leanmachine MAIN [FILE [MODULE]]` builds a program from Lean's own code and the module
`LeanMachine.Compile`, and runs `LeanMachine.Compile.MAIN` on the contents of `FILE`,
after a line with the name `MODULE` if there is one.

* `--native` runs the same function with Lean itself, for comparison.
* `--olean=PATH` has `compile` also write the compiled module there, and the files that Lean
  writes with it. `--ilean=PATH` and `--c=PATH` have it write what `lean -i` and `lean -c` write,
  and `--export=PATH` the export for proof checkers, instead of to the standard output. The
  program can write only these files, which are opened before it starts.
* `--answers=PATH` answers the program's requests for files as the host did in a run that recorded
  them there (`LeanMachine.AsLean`). Without it there are none.
* `--trace` says where the program was when it trapped.
* `--at=N` says where it is after `N` steps, for any number of such options.
* `leanmachine check FILE [MODULE...]` has Lean's kernel check what `compile` wrote for a
  file that imports these modules.
* `--image=PATH` writes the program to a file instead of running it, for the implementation in
  `rust`. `FILE` then only says what to import.
* `--rust=PATH` writes a Rust program instead, for the functions in `LeanMachine.Bench`, which are
  `MAIN` too.
* For other programs, `--rust=DIR` writes a Rust package, and `--args=PATH` what it needs besides a
  file to compile: which files to import, and a table of functions. `--size=N` sets how large its
  crates are.
* `leanmachine build DIR MODULE... --out=OUT` compiles these modules from their sources in `DIR`,
  and those of their imports that are there too, each after those it imports, with the compiler
  translated to Rust (`--program=PATH` says where it is). `--jobs=N` compiles up to `N` at a time,
  and `--threads=N` gives each that many threads. With `--machine=PATH`, the machine in Rust at
  `PATH` compiles them instead, and with `--native` Lean itself. See `LeanMachine.Build`.
* `leanmachine lean ARGS...` compiles a module as Lake asks `lean` to, with the compiler translated
  to Rust, in the Rust package that `--compiler=DIR` names. It answers the program's requests for
  files in the directories that `--read=DIR` names. The program runs in a sandbox, or with
  `--sandbox=best` in as much of one as the system allows, or with `--sandbox=off` in none. See
  `LeanMachine.AsLean`.
* `leanmachine kernel MODULE...` compares the machine's kernel with Lean's own on the declarations
  of these modules, and with `--wrong` on wrong ones made from them.
* `leanmachine prims PATH` writes the results of many primitive operations, for the same purpose.
* `leanmachine missing` lists the functions that cannot be translated.
-/

open Lean LeanMachine LeanMachine.Core

instance : Inhabited Act := ⟨.trap .unreachable⟩

open AsLean (isLean)

/-- The functions that a file can call in the compiler translated to Rust, by the numbers that the
translation gave them. -/
def functions (env : Environment) (built : Load.Built) : AsLean.Functions :=
  let numbers := ToRust.numbers built.names
  let entries : Std.HashMap Name (Nat × FnId) := built.table.foldl (fun s (n, e) => s.insert n e) {}
  { start := built.start
    modules := (env.header.moduleNames.filter isLean).map fun m =>
      (m, (Load.codeOf env #[m]).filterMap fun n => (entries[n]?).map fun (arity, f) => (n, arity, numbers[f]!)) }

/-- What the compiler translated to Rust needs besides a file to compile: the files of `modules`,
which it imports, and a table of their functions. -/
def argsImage (fs : AsLean.Functions) (modules : Array Name) : IO ByteArray := do
  return AsLean.argsImage fs (modules.filter isLean) (← Olean.paths modules)

/-- The program for `compile`, with code for all that a file can import, as in Rust. -/
def compileForAll (env : Environment) : Load.Built :=
  Load.build env `LeanMachine.Compile.compileWith `LeanMachine.Support (args := 4)
    (table := Load.codeOf env (env.header.moduleNames.filter isLean))

/-- Repeats `act`, as `drive` does, and counts. Stops after `limit` steps, when
there are more than `shown` messages, or when there is something to write to a file. -/
partial def loop (prog : Program) (limit shown : Nat) (n : Nat) (c : Cfg) : Nat × Act :=
  if n ≥ limit || c.heap.output.size > shown || !c.heap.writes.isEmpty then (n, .local c)
  else match act prog .main c with
    | .local c => loop prog limit shown (n + 1) c
    | a => (n, a)

/-- The functions that contain the given bodies, found by address. -/
unsafe def findBodies (prog : Program) (names : Array Name) (bs : Array Body) : Array Name := Id.run do
  let wanted : Std.HashSet USize := bs.foldl (fun s b => s.insert (ptrAddrUnsafe b)) {}
  let rec visit (n : Name) (b : Body) (found : Std.HashMap USize Name) : Std.HashMap USize Name :=
    let found := if wanted.contains (ptrAddrUnsafe b) then found.insert (ptrAddrUnsafe b) n else found
    match b with
    | .bind _ b | .drop _ b | .setField _ _ _ b | .setScalar _ _ _ _ _ b | .setTag _ _ b => visit n b found
    | .join _ jp b => visit n b (visit n jp found)
    | .case _ alts d =>
      let found := alts.foldl (fun f (_, b) => visit n b f) found
      match d with | some b => visit n b found | none => found
    | _ => found
  let mut found := {}
  for f in prog, n in names do found := visit n f.body found
  return bs.map fun b => found.getD (ptrAddrUnsafe b) `unknown

def clip (s : String) (n : Nat) : String := if s.length > n then (s.take n).toString ++ "…" else s

/-- A value, down to a limited depth. -/
partial def summary (names : Array Name) (d : Nat) (v : Val) : String :=
  let all (xs : Array Val) : String :=
    " ".intercalate ((xs.extract 0 12).toList.map (summary names (d - 1))) ++
      (if xs.size > 12 then s!" …{xs.size}" else "")
  match v with
  | .nat n => s!"{n}"
  | .int n => s!"{n}i"
  | .uint _ n => s!"{n}u"
  | .str s => clip (repr s).pretty 80
  | .ctor t fs s _ =>
    if fs.isEmpty then s!"#{t}" else if d = 0 then s!"(#{t} …)"
    else s!"(#{t} {all fs}{if s.size > 0 then s!" | {s.size}b" else ""})"
  | .clo f args => if d = 0 then s!"<{names[f]?.getD `unknown}>" else s!"<{names[f]?.getD `unknown} {all args}>"
  | .array xs => if d = 0 then s!"[…{xs.size}]" else s!"[{all xs}]"
  | .erased => "_"
  | .ref _ i => s!"ref{i}"
  | .cell _ i => s!"cell{i}"
  | .thunk _ i => s!"thunk{i}"
  | .bytes b => s!"bytes{b.size}"
  | .float b => s!"{Float.ofBits b}"
  | _ => "?"

unsafe def trace (prog : Program) (names : Array Name) (c : Cfg) : IO Unit := do
  let mut bodies := #[]
  let mut cur := ""
  match c.control with
  | .run env _ b =>
    bodies := bodies.push b
    let instr := match b with
      | .bind e _ => clip (toString (repr e)) 300
      | .ret x => s!"ret {repr x}"
      | .case x alts _ => s!"case {x} {alts.map (fun (p : Nat × Body) => p.1)}"
      | .jmp j ys => s!"jmp {j} {repr ys}"
      | _ => "…"
    cur := s!"at {instr}\n"
    for v in env, i in [0:env.size] do cur := cur ++ s!"  {i}: {summary names 2 v}\n"
  | .ret v => cur := s!"returning {summary names 2 v}"
  | .apply f args => cur := s!"applying {summary names 2 f} to {args.map (summary names 2)}"
  let lines : Array (Option Body × String) := c.stack.toArray.map fun
    | .bind _ _ b => (some b, "")
    | .const f => (none, s!"constant {names[f]!}")
    | .app _ => (none, "more arguments")
    | .applyTo f => (none, s!"apply {summary names 0 f}")
    | .thunk i => (none, s!"thunk {i}")
    | .wait => (none, "wait")
    | .finish i => (none, s!"end of thread {i}")
  let found := findBodies prog names (bodies ++ lines.filterMap (·.1))
  IO.println cur
  let mut k := bodies.size
  if k > 0 then IO.println s!"in {found[0]!}"
  let mut shown := 0
  for (b, s) in lines do
    if shown < 45 then
      IO.println s!"  {if b.isSome then (found[k]!).toString else s}"
    if b.isSome then k := k + 1
    shown := shown + 1
  IO.println s!"  ({lines.size} frames)"

unsafe def main (args : List String) : IO UInt32 := do
  let debug := args.contains "--trace"
  let native := args.contains "--native"
  let stops := args.filterMap fun a => (a.dropPrefix? "--at=").bind (·.toNat?)
  let rust? := args.findSome? fun a => (a.dropPrefix? "--rust=").map (·.toString)
  let image? := args.findSome? fun a => (a.dropPrefix? "--image=").map (·.toString)
  let olean? := args.findSome? fun a => (a.dropPrefix? "--olean=").map (·.toString)
  let options := args
  let args := args.filter (!·.startsWith "--")
  let mainName :: rest := args | throw (.userError "usage: leanmachine MAIN [FILE [MODULE]]")
  if mainName == "lean" then
    let compiler : System.FilePath := ((options.findSome? (·.dropPrefix? "--compiler=")).map (·.toString)).getD "rust/target/compiler"
    let roots := options.filterMap fun a => (a.dropPrefix? "--read=").map (·.toString : _ → System.FilePath)
    let sandbox := ((options.findSome? (·.dropPrefix? "--sandbox=")).map (·.toString)).getD "require"
    let ours (a : String) := a.startsWith "--compiler=" || a.startsWith "--read=" || a.startsWith "--sandbox="
    let r ← IO.ofExcept (AsLean.Request.parse (options.erase "lean" |>.filter (!ours ·)))
    let fs ← AsLean.Functions.load (compiler / "functions")
    return ← AsLean.run r fs (compiler / "target" / "release" / "program") roots.toArray sandbox
  if mainName == "kernel" then
    initSearchPath (← findSysroot)
    let modules := (rest.map (·.toName)).toArray
    let env ← importModules (modules.map fun m => { module := m, importAll := true }) {}
    KernelTest.compare env modules (options.contains "--wrong")
    return 0
  let input ← if mainName == "build" then pure "" else match rest with
    | [f] => if mainName == "prims" then pure "" else IO.FS.readFile f
    | f :: m :: _ => if mainName == "check" then IO.FS.readFile f else pure (m ++ "\n" ++ (← IO.FS.readFile f))
    | [] => pure ""
  if mainName == "check" then
    initSearchPath (← findSysroot)
    let s ← Check.check input (rest.drop 1 |>.map (·.toName)).toArray
    IO.println s!"{s.checked} declarations checked, {s.skipped} unsafe or partial ones skipped, axioms: {s.axioms}"
    return 0
  if mainName == "prims" then
    let some path := rest.head? | throw (.userError "usage: leanmachine prims PATH")
    let (bytes, n) := Image.primCases ()
    IO.FS.writeBinFile path bytes
    IO.println s!"{n} cases"
    return 0
  let bench? := Bench.all.lookup mainName
  if let (some f, true) := (bench?, native) then
    let t0 ← IO.monoMsNow
    IO.print (f input)
    IO.eprintln s!"finished after {(← IO.monoMsNow) - t0} ms"
    return 0
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let t0 ← IO.monoMsNow
  let env ← importModules (leakEnv := true)
    #[{ module := `Lean }, { module := `LeanMachine.Support },
      { module := if bench?.isSome then `LeanMachine.Bench else `LeanMachine.Compile }] {}
  if mainName == "build" then
    let dir :: roots@(_ :: _) := rest | throw (.userError "usage: leanmachine build DIR MODULE... --out=OUT")
    let some out := options.findSome? (·.dropPrefix? "--out=") | throw (.userError "build: no --out=OUT")
    let jobs := (options.findSome? fun a => (a.dropPrefix? "--jobs=").bind (·.toNat?)).getD 1
    let backend ← if native then pure Build.Backend.native
      else if let some m := options.findSome? (·.dropPrefix? "--machine=") then pure (.interpreted m.toString)
      else
        let program := ((options.findSome? (·.dropPrefix? "--program=")).map (·.toString)).getD
          "rust/target/compiler/target/release/program"
        let built := compileForAll env
        let fs := functions env built
        IO.eprintln s!"{built.program.size} functions, in {(← IO.monoMsNow) - t0} ms"
        pure (.translated program (fun imports => do argsImage fs (← Olean.closure imports))
          (options.findSome? fun a => (a.dropPrefix? "--threads=").bind (·.toNat?)))
    let modules ← Build.plan (dir : String) (roots.map (·.toName)).toArray
    IO.eprintln s!"{modules.size} modules to compile"
    let outcomes ← Build.run backend out.toString modules jobs
    let ok := outcomes.filter fun | (_, .ok _) => true | _ => false
    IO.println s!"{ok.size} of {modules.size} modules compiled"
    return if ok.size == modules.size then 0 else 1
  if native then
    if let (some path, "compile") := (olean?, mainName) then
      let run ← IO.ofExcept (env.evalConst (System.FilePath → String → IO Unit) {} `LeanMachine.Compile.compileTo)
      run path input
      return 0
    let run ← IO.ofExcept (env.evalConst (String → IO Unit) {} (`LeanMachine.Compile ++ mainName.toName))
    run input
    return 0
  let compiling := mainName == "compile"
  let modules ← if !compiling then pure #[] else
    let header ← parseImports' (input.dropWhile (· != '\n')).toString (rest.headD "")
    Olean.closure (header.imports.map (·.module))
  let main := match mainName with
    | "missing" => `hello
    | "compile" => `compileWith
    | s => s.toName
  let inProgram := modules.filter isLean
  let args? := options.findSome? fun a => (a.dropPrefix? "--args=").map (·.toString)
  -- A program in Rust takes long to build, so it has what any file can import.
  let forAll := compiling && (rust?.isSome || args?.isSome)
  if forAll && image?.isSome then throw (.userError "--image is for another program than --rust and --args")
  let built ← if bench?.isSome then
      let (built, src) := Load.buildPure env (`LeanMachine.Bench ++ mainName.toName)
      if let some path := rust? then
        let small ← Types.smallResults env ToRust.maxOut
        IO.FS.writeFile path (ToRust.program built.program built.names src.decl? (small[·]?) built.start)
      for m in built.missing do IO.eprintln s!"not translated: {m}"
      pure built
    else
      pure <| if forAll then compileForAll env else Load.build env (`LeanMachine.Compile ++ main) `LeanMachine.Support
        (args := if compiling then 4 else 1) (table := Load.codeOf env inProgram)
  if let (some path, true) := (rust?, bench?.isNone) then
    let modules := Load.modulesOf env
    let size := (options.findSome? fun a => (a.dropPrefix? "--size=").bind (·.toNat?)).getD 30000
    let ids := ToRust.numbers built.names
    -- What was written there before.
    let old := (path : System.FilePath) / "plan.txt"
    let earlier ← if ← old.pathExists then pure ((ToRust.Earlier.parse (← IO.FS.readFile old)).getD #[]) else pure #[]
    let plan := ToRust.plan built.program (fun f => (built.names[f]?.bind (modules[·]?)).getD env.header.moduleNames.size) size ids earlier
    let total := plan.sizes.foldl (· + ·) 0
    IO.eprintln s!"{plan.crates.size} crates, {total} instructions, largest group {plan.largest}, largest crate {plan.sizes.foldl max 0}, {plan.level.foldl max 0 + 1} levels, longest path {plan.path}"
    let small ← Types.smallResults env ToRust.maxOut
    let t1 ← IO.monoMsNow
    IO.eprintln s!"planned in {t1 - t0} ms"
    let changed ← ToRust.writeCrates path ((← IO.FS.realPath "rust").toString) built.program built.names
      (Load.sourceOf env).decl? (small[·]?) built.start (built.table.map (·.2.2)) plan ids
    (functions env built).save ((path : System.FilePath) / "functions")
    IO.eprintln s!"written in {(← IO.monoMsNow) - t1} ms, {changed} crates changed"
  if let some path := args? then
    IO.FS.writeBinFile path (← argsImage (functions env built) modules)
  if (rust?.isSome || args?.isSome) && image?.isNone then return 0
  let prog := built.program
  IO.eprintln s!"{prog.size} functions, {built.missing.size} untranslated"
  if mainName == "missing" then
    -- The constants that initializers define have no code either.
    for m in built.missing do
      if !m.endsWith "no compiled body" then IO.println m
    return 0
  let t1 ← IO.monoMsNow
  IO.eprintln s!"built in {t1 - t0} ms"
  if let some path := image? then
    let (table, ids) := Load.tableVal built.table 0
    IO.FS.writeBinFile path <|
      Image.image prog built.names built.start (← Olean.paths modules) (if compiling then #[table] else #[]) ids
    return 0
  let (files, ids) ← Olean.files modules 0
  let (table, ids) := Load.tableVal built.table ids
  let t2 ← IO.monoMsNow
  if modules.size > 0 then
    IO.eprintln s!"loaded {modules.size} modules, {ids} objects, {built.table.size} functions to call in {t2 - t1} ms"
  let answers ← match options.findSome? (·.dropPrefix? "--answers=") with
    | some p => IO.ofExcept (AsLean.readRecord (← IO.FS.readFile p.toString))
    | none => pure #[]
  let wanted ← IO.ofExcept (Olean.outputFiles options)
  let outputs ← Olean.Outputs.open wanted
  let names := wanted.map (·.1)
  let args := if compiling then #[.str input, .array files, table, .array (names.map .str)] else #[.str input]
  let t1 := t2
  let initial : Unit → Cfg := fun _ =>
    { control := .apply (.clo built.start #[]) args, ids, heap := { inputIds := ids, files := names.size, answers } }
  let rec go (n report : Nat) (shown : Nat) (outputs : Olean.Outputs) (c : Cfg) : IO UInt32 := do
    let (n, a) := loop prog report shown n c
    match a with
    | .local c =>
      for s in c.heap.output.extract shown c.heap.output.size do IO.print s
      (← IO.getStdout).flush
      let mut outputs := outputs
      for (k, pos, b) in c.heap.writes do outputs ← outputs.write k pos b
      let c := { c with heap.writes := #[] }
      let mut report := report
      if n ≥ report then
        IO.eprintln s!"[{n / 1000000}M steps, {(← IO.monoMsNow) - t1} ms, {c.heap.refs.size} refs, {c.heap.cells.size} cells]"
        report := report + 200000000
      go n report c.heap.output.size outputs c
    | .finish v =>
      IO.eprintln s!"finished after {n} steps, {(← IO.monoMsNow) - t1} ms: {summary built.names 3 v}"
      outputs.finish (v matches .ctor 0 ..)
      return if v matches .ctor 0 .. then 0 else 1
    | .trap e =>
      outputs.finish false
      IO.eprintln s!"trap after {n} steps, {(← IO.monoMsNow) - t1} ms: {repr e}"
      if !debug then return 1
      if let (_, .local c) := loop prog n 1000000000 0 (initial ()) then
        trace prog built.names c
        -- In a deadlock, the question is what the other threads wait for.
        if e == .deadlock then
          for cell in c.heap.cells, i in [0:c.heap.cells.size] do
            if let .pending ws := cell then
              for stack in ws do
                IO.println s!"--- waiting for cell {i}:"
                trace prog built.names { c with stack, control := .ret .unit }
      return 1
    | _ => IO.eprintln "the program started another machine task"; return 1
  let mut at_ := (0, initial ())
  for n in stops.mergeSort do
    if let (_, .local c) := loop prog n 1000000000 at_.1 at_.2 then
      IO.println s!"--- after {n} steps"
      trace prog built.names c
      at_ := (n, c)
  if !stops.isEmpty then
    outputs.finish false
    return 0
  go 0 200000000 0 outputs (initial ())
