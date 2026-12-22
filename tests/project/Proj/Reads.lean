/-! Files that a module reads besides its imports, which the machine asks the host for. Lake runs
`lean` in the directory of the project, which paths that are not absolute are relative to. -/

def note : String := include_str "data/note.txt"
#eval note
#eval show IO Nat from do return (← IO.FS.lines "Proj/data/note.txt").size
#eval show IO Bool from System.FilePath.isDir "Proj/data"
#eval show IO Bool from System.FilePath.pathExists "Proj/data/missing.txt"
#eval show IO String from do
  try discard <| IO.FS.readFile "Proj/data/missing.txt"; return "read" catch e => return s!"{e}"
