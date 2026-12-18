#!/bin/bash
# Runs the Lean compiler on the machine, and compares it with Lean itself.
# Takes about three minutes and up to 3 GB of memory for each of three parallel runs.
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
compare() { # NAME FILE MODULE
  "$exe" compile "$2" "$3" --native > "$out/$1.native" 2> "$out/$1.native.err" &&
    test -s "$out/$1.native" || { bad "$1: Lean itself fails"; cat "$out/$1.native.err"; return 1; }
  machine compile "$2" "$3" > "$out/$1.machine" 2> "$out/$1.err" ||
    { bad "$1: the machine fails"; tail -5 "$out/$1.err"; return 1; }
  cmp "$out/$1.native" "$out/$1.machine" || { bad "$1: the results differ"; return 1; }
  ok "$1: same result as Lean, $(wc -l < "$out/$1.machine") lines, $(tail -1 "$out/$1.err")"
  "$exe" check "$out/$1.machine" > "$out/$1.check" 2>&1 || { bad "$1: rejected"; cat "$out/$1.check"; return 1; }
  ok "$1: $(cat "$out/$1.check")"
}

rejected() { # The compiler must report the error in this file.
  if machine compile tests/Wrong.lean Wrong > "$out/wrong" 2>&1; then bad "wrong: accepted"; return 1; fi
  grep -q 'Wrong.lean:4:38: error' "$out/wrong" || { bad "wrong: no error message"; cat "$out/wrong"; return 1; }
  ok "wrong: the error is reported"
}

# The first part of the prelude, up to an empty line after the order of numbers.
n=$(awk 'seen && /^$/ {print NR; exit} /^instance Nat.decLe /{seen=1}' "$prelude")
{ head -n "$n" "$prelude"; cat tests/Terms.lean; } > "$out/Terms.lean"

compare terms "$out/Terms.lean" Terms & a=$!
compare prelude "$prelude" Init.Prelude & b=$!
rejected & c=$!
wait $a || failed=1
wait $b || failed=1
wait $c || failed=1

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
