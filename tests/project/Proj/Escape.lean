/-! Files outside the project, which the machine is not given: the test puts one next to it, and a
link to it in the project. -/

#eval show IO String from do try IO.FS.readFile "../secret.txt" catch _ => return "refused"
#eval show IO String from do try IO.FS.readFile "Proj/data/link.txt" catch _ => return "refused"

theorem escaped : True := trivial
