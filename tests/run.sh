#!/bin/bash
# Runs the Lean compiler on the machine, and compares it with Lean itself.
# Takes a few minutes. Up to three runs at a time, of up to 3 GB of memory each.
set -u
cd "$(dirname "$0")/.."
lake build leanmachine LeanMachine || exit 1
exe=.lake/build/bin/leanmachine
prelude="$(lake env lean --print-prefix)/src/lean/Init/Prelude.lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
failed=0
ok() { echo "ok: $1"; }
bad() { echo "FAILED: $1"; failed=1; }

# A run on the machine. The stack is unlimited because reading deep terms recurses.
machine() { (ulimit -s unlimited -v "${LIMIT_KB:-12000000}"; timeout 1800 "$exe" "$@"); }

# Both compilers must write the same bytes, and Lean's kernel must accept them.
compare() { # NAME FILE MODULE [IMPORTS...]
  "$exe" compile "$2" "$3" --native > "$out/$1.native" 2> "$out/$1.native.err" &&
    test -s "$out/$1.native" || { bad "$1: Lean itself fails"; cat "$out/$1.native.err"; return 1; }
  machine compile "$2" "$3" > "$out/$1.machine" 2> "$out/$1.err" ||
    { bad "$1: the machine fails"; tail -5 "$out/$1.err"; return 1; }
  cmp "$out/$1.native" "$out/$1.machine" || { bad "$1: the results differ"; return 1; }
  ok "$1: same result as Lean, $(wc -l < "$out/$1.machine") lines, $(tail -1 "$out/$1.err")"
  "$exe" check "$out/$1.machine" "${@:4}" > "$out/$1.check" 2>&1 || { bad "$1: rejected"; cat "$out/$1.check"; return 1; }
  ok "$1: $(cat "$out/$1.check")"
}

rejected() { # FILE MODULE POSITION: the compiler must report the error there, as Lean does.
  "$exe" compile "$1" "$2" --native > "$out/$2.native" 2>/dev/null
  if machine compile "$1" "$2" > "$out/$2.machine" 2> "$out/$2.err"; then bad "$2: accepted"; return 1; fi
  grep -q "$2.lean:$3: error" "$out/$2.machine" || { bad "$2: no error message"; cat "$out/$2.err"; return 1; }
  cmp "$out/$2.native" "$out/$2.machine" || { bad "$2: other messages than Lean"; return 1; }
  ok "$2: the error is reported, as Lean does"
}

prints() { # PROGRAM OUTPUT
  local got; got=$(machine "$1" 2> "$out/$1.err")
  [ "$got" = "$2" ] && ok "$1: $got" || { bad "$1: printed '$got'"; cat "$out/$1.err"; return 1; }
}

deadlocks() { # A real deadlock must not be taken for a dropped promise.
  if machine deadlock > "$out/deadlock" 2> "$out/deadlock.err"; then bad "deadlock: finished"; return 1; fi
  grep -q 'trap .*deadlock' "$out/deadlock.err" && ok "deadlock: trapped" || { bad "deadlock: no trap"; return 1; }
}

# The first part of the prelude, up to an empty line after the order of numbers.
n=$(awk 'seen && /^$/ {print NR; exit} /^instance Nat.decLe /{seen=1}' "$prelude")
{ head -n "$n" "$prelude"; cat tests/Terms.lean; } > "$out/Terms.lean"

# A module that the program does not contain, compiled by Lean.
lean="$(lake env lean --print-prefix)/bin/lean"
"$lean" -o "$out/Lib.olean" tests/Lib.lean || exit 1
export LEAN_PATH="$out"

# Each job runs in a process of its own, so failures are collected in a file.
run() {
  while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-3}" ]; do wait -n; done
  { "$@" || echo "$*" >> "$out/failures"; } &
}
run compare prelude "$prelude" Init.Prelude
run compare terms "$out/Terms.lean" Terms
run compare imports tests/Imports.lean Imports Init
run compare library tests/UsesLib.lean UsesLib Init Lib
run rejected tests/Wrong.lean Wrong 4:38
run rejected tests/Wrong2.lean Wrong2 2:48
run prints streams "a1 a2; b1 b2"
run prints promises "(some 7) none"
run deadlocks
wait
test -e "$out/failures" && failed=1

# The check must not accept just anything: state a theorem with another one's proof.
if test -s "$out/prelude.machine"; then
  python3 -I - "$out/prelude.machine" > "$out/forged" <<'P'
import json, sys
lines = open(sys.argv[1]).read().splitlines()
thms = [i for i, l in enumerate(lines) if l.startswith('{"thm"')]
first, last = (json.loads(lines[i]) for i in (thms[0], thms[-1]))
last["thm"]["value"] = first["thm"]["value"]
lines[thms[-1]] = json.dumps(last)
print("\n".join(lines))
P
  if "$exe" check "$out/forged" > "$out/forged.out" 2>&1; then bad "forged: accepted"
  elif grep -q 'rejected by the kernel' "$out/forged.out"; then ok "forged: $(head -1 "$out/forged.out")"
  else bad "forged: rejected for another reason"; cat "$out/forged.out"; fi
fi
exit $failed
