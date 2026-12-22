import LeanMachine.AsLean

/-!
# lean-machine-host

What Lake runs in place of `lean`: `lean-machine-host [--compiler=DIR] [--read=DIR]...
[--sandbox=MODE] ARGS...` takes the arguments that Lake gives `lean` to compile a module, and
compiles it with `lean-machine-compiler`, the compiler translated to Rust, which is in `--compiler=DIR`
with the table of its functions, or where Cargo built it there. It answers the compiler's requests for files in the directories that
`--read=DIR` names. The compiler runs in a sandbox, or with `--sandbox=best` in as much of one as
the system allows, or with `--sandbox=off` in none. See `LeanMachine.AsLean`.
-/

open LeanMachine

unsafe def main (args : List String) : IO UInt32 := do
  let compiler : System.FilePath := ((args.findSome? (·.dropPrefix? "--compiler=")).map (·.toString)).getD "rust/target/compiler"
  let roots := args.filterMap fun a => (a.dropPrefix? "--read=").map (·.toString : _ → System.FilePath)
  let sandbox := ((args.findSome? (·.dropPrefix? "--sandbox=")).map (·.toString)).getD "require"
  let ours (a : String) := a.startsWith "--compiler=" || a.startsWith "--read=" || a.startsWith "--sandbox="
  let r ← IO.ofExcept (AsLean.Request.parse (args.filter (!ours ·)))
  let fs ← AsLean.Functions.load (compiler / "functions")
  -- In a release it is in the directory itself; where Cargo built it, under `target`.
  let program := compiler / "lean-machine-compiler"
  let program ← if ← program.pathExists then pure program else pure (compiler / "target" / "release" / "lean-machine-compiler")
  AsLean.run r fs program roots.toArray sandbox
