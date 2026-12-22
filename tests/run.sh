#!/bin/bash
# Runs the Lean compiler on the machine, and compares it with Lean itself. Runs the same
# programs on the machine written in Rust, which must do the same in as many steps.
# Takes a few minutes. Up to three runs at a time, of up to 3 GB of memory each.
set -u
cd "$(dirname "$0")/.."
lake build lean-machine-dev lean-machine-check LeanMachine LeanMachine.Bench || exit 1
(cd rust && cargo build --release -j "$(nproc)") || exit 1
# The unit tests of the Rust code, with the runtime as the interpreter has it and as compiled
# programs have it.
(cd rust && cargo test --release -q -j "$(nproc)" --workspace && cargo test --release -q -j "$(nproc)" --lib --features threads) \
  > "${TMPDIR:-/tmp}/lean-machine-cargo-test.$$" 2>&1 || { cat "${TMPDIR:-/tmp}/lean-machine-cargo-test.$$"; exit 1; }
grep -hE 'test result: ok\. [1-9]' "${TMPDIR:-/tmp}/lean-machine-cargo-test.$$" | sed 's/^/ok: rust: /'; rm -f "${TMPDIR:-/tmp}/lean-machine-cargo-test.$$"
exe=.lake/build/bin/lean-machine-dev
check=.lake/build/bin/lean-machine-check
rust=rust/target/release/lean-machine-interp
prelude="$(lake env lean --print-prefix)/src/lean/Init/Prelude.lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
failed=0
ok() { echo "ok: $1"; }
bad() { echo "FAILED: $1"; failed=1; }

# The files that Lean writes for a compiled module, next to the .olean file.
parts=(.olean .olean.server .olean.private .ir.sig .ir)
# Two runs must write the same files with the same bytes. Prints how many there are.
sameFiles() { # A B: paths that end in .olean
  local p a b n=0
  for p in "${parts[@]}"; do
    a=${1%.olean}$p; b=${2%.olean}$p
    if [ -e "$a" ] || [ -e "$b" ]; then cmp "$a" "$b" || return 1; n=$((n + 1)); fi
  done
  echo "$n"
}
# A run that failed must leave no files behind.
noFiles() { # PATH that ends in .olean
  local p
  for p in "${parts[@]}"; do ! [ -e "${1%.olean}$p" ] || return 1; done
}

# A run on the machine. The stack is unlimited because reading deep terms recurses.
machine() { (ulimit -s unlimited -v "${LIMIT_KB:-12000000}"; timeout 1800 "$exe" "$@"); }

# The Rust machine must print the same as the one in Lean, and end in the same way after the
# same number of steps.
# The compiler also writes the compiled module, which must be the same.
same() { # NAME PROGRAM [FILE MODULE]: the run in Lean wrote NAME.machine and NAME.err, and NAME.machine.olean
  "$exe" "${@:2}" --image="$out/$1.img" 2> "$out/$1.img.err" || { bad "$1: no image"; return 1; }
  local olean=(); [ "$2" = compile ] && olean=(--olean="$out/$1.rust.olean")
  timeout 1800 "$rust" "$out/$1.img" "${@:3}" "${olean[@]}" > "$out/$1.rust" 2> "$out/$1.rust.err"
  rm "$out/$1.img"
  cmp "$out/$1.machine" "$out/$1.rust" || { bad "$1: Rust prints something else"; return 1; }
  if [ "$2" = compile ]; then
    sameFiles "$out/$1.machine.olean" "$out/$1.rust.olean" > /dev/null || { bad "$1: Rust writes another .olean"; return 1; }
  fi
  local a b
  a=$(grep -oE '(finished|trap) after [0-9]+ steps' "$out/$1.err"); b=$(grep -oE '(finished|trap) after [0-9]+ steps' "$out/$1.rust.err")
  test -n "$a" && test "$a" = "$b" || { bad "$1: $a, but in Rust: $(tail -1 "$out/$1.rust.err")"; return 1; }
  ok "$1: the same in Rust, $(grep -E '^(finished|trap) after' "$out/$1.rust.err")"
}

# Small programs, translated to Rust. They must print the same as with Lean's own compiler and on
# both machines. With one thread at a time they allocate as many objects as on the one in Rust. With
# many at once, the order changes from run to run, so those that have tasks run often.
translated() { # NAME INPUT...
  local names=() pair n
  mkdir -p "$out/gen/src/bin"
  cat > "$out/gen/Cargo.toml" <<T
[package]
name = "gen"
version = "0.1.0"
edition = "2021"
[dependencies]
lean-machine-runtime = { path = "$PWD/rust", features = ["threads"] }
[profile.release]
panic = "abort"
T
  for pair in "$@"; do
    n=${pair%=*}; names+=("$n"); echo "${pair#*=}" > "$out/$n.in"
    "$exe" "$n" --rust="$out/gen/src/bin/$n.rs" --image="$out/$n.img" 2> "$out/$n.gen.err" || { bad "$n: not translated"; return 1; }
    ! grep "not translated" "$out/$n.gen.err" || { bad "$n: not translated"; return 1; }
  done
  (cd "$out/gen" && CARGO_TARGET_DIR="$out/gen/target" cargo build --release --offline -q -j "${BUILD_JOBS:-4}") ||
    { bad "translated programs do not build"; return 1; }
  local failed=0
  for n in "${names[@]}"; do
    if [ "$n" = stuck ]; then
      # Lean itself would wait for ever.
      timeout 60 "$rust" "$out/$n.img" "$out/$n.in" > /dev/null 2> "$out/$n.rust.err"; local code=$?
      timeout 60 "$out/gen/target/release/$n" --threads=8 "$out/$n.in" > /dev/null 2> "$out/$n.parallel.err"
      [ $? = 1 ] && grep -q '^trap: deadlock' "$out/$n.parallel.err" || { bad "$n: no deadlock with many threads"; failed=1; }
      timeout 60 "$out/gen/target/release/$n" --threads=1 "$out/$n.in" > "$out/$n.compiled" 2> "$out/$n.compiled.err"
      [ $? = 1 ] && [ $code = 1 ] && [ ! -s "$out/$n.compiled" ] && grep -q '^trap after .*deadlock' "$out/$n.rust.err" &&
        grep -q '^trap: deadlock' "$out/$n.compiled.err" && ok "$n: trapped, also compiled" || { bad "$n: no deadlock"; failed=1; }
      continue
    fi
    "$exe" "$n" "$out/$n.in" --native > "$out/$n.native" 2>/dev/null
    machine "$n" "$out/$n.in" > "$out/$n.machine" 2> "$out/$n.err" || { bad "$n: the machine fails"; failed=1; }
    "$rust" "$out/$n.img" "$out/$n.in" > "$out/$n.rust" 2> "$out/$n.rust.err" || { bad "$n: Rust fails"; failed=1; }
    "$out/gen/target/release/$n" --threads=1 "$out/$n.in" > "$out/$n.compiled" 2> "$out/$n.compiled.err"
    cmp "$out/$n.native" "$out/$n.machine" && cmp "$out/$n.native" "$out/$n.rust" || { bad "$n: the machines differ from Lean"; failed=1; }
    cmp "$out/$n.native" "$out/$n.compiled" || { bad "$n: compiled code differs"; tail -1 "$out/$n.compiled.err"; failed=1; continue; }
    [ "$(tail -1 "$out/$n.rust.err")" = "$(tail -1 "$out/$n.compiled.err")" ] || { bad "$n: other allocations"; failed=1; continue; }
    local times=2 i; case $n in tasks|refs) times=50 ;; esac
    for ((i = 0; i < times; i++)); do
      timeout 60 "$out/gen/target/release/$n" --threads=8 "$out/$n.in" > "$out/$n.parallel" 2> "$out/$n.parallel.err" &&
        cmp "$out/$n.native" "$out/$n.parallel" ||
        { bad "$n: differs with many threads"; tail -1 "$out/$n.parallel.err"; failed=1; continue 2; }
    done
    ok "$n: the same compiled, $(cat "$out/$n.compiled"), $(tail -1 "$out/$n.compiled.err")"
  done
  return $failed
}

# Both compilers must write the same bytes, and Lean's kernel must accept them. So must the
# compiled modules.
compare() { # NAME FILE MODULE [IMPORTS...]
  "$exe" compile "$2" "$3" --native --olean="$out/$1.native.olean" > "$out/$1.native" 2> "$out/$1.native.err" &&
    test -s "$out/$1.native" || { bad "$1: Lean itself fails"; cat "$out/$1.native.err"; return 1; }
  machine compile "$2" "$3" --olean="$out/$1.machine.olean" > "$out/$1.machine" 2> "$out/$1.err" ||
    { bad "$1: the machine fails"; tail -5 "$out/$1.err"; return 1; }
  cmp "$out/$1.native" "$out/$1.machine" || { bad "$1: the results differ"; return 1; }
  ok "$1: same result as Lean, $(wc -l < "$out/$1.machine") lines, $(tail -1 "$out/$1.err")"
  # Byte for byte, or else the same values: the machine cannot always tell which large numbers
  # Lean has more than one copy of (see `emitNat` in `Files.lean`).
  local found; found=$(python3 -I tests/oleans.py "$out/$1.native.olean" "$out/$1.machine.olean") ||
    { bad "$1: the compiled module differs: $found"; return 1; }
  ok "$1: the same compiled module as Lean, $found"
  "$check" "$out/$1.machine" "${@:4}" > "$out/$1.check" 2>&1 || { bad "$1: rejected"; cat "$out/$1.check"; return 1; }
  ok "$1: $(cat "$out/$1.check")"
  same "$1" compile "$2" "$3"
}

rejected() { # FILE MODULE POSITION: the compiler must report the error there, as Lean does, and write no module.
  "$exe" compile "$1" "$2" --native > "$out/$2.native" 2>/dev/null
  if machine compile "$1" "$2" --olean="$out/$2.machine.olean" > "$out/$2.machine" 2> "$out/$2.err"; then bad "$2: accepted"; return 1; fi
  grep -q "$2.lean:$3: error" "$out/$2.machine" || { bad "$2: no error message"; cat "$out/$2.err"; return 1; }
  cmp "$out/$2.native" "$out/$2.machine" || { bad "$2: other messages than Lean"; return 1; }
  noFiles "$out/$2.machine.olean" || { bad "$2: files written"; return 1; }
  ok "$2: the error is reported, as Lean does"
  same "$2" compile "$1" "$2"
}

# A project built on the machine alone: it compiles Lib, and then UsesLib, which imports what it
# wrote. Lean does the same with its own files, and must also accept the machine's.
chain() {
  local c="$out/chain" n="$out/chain.lean" found
  mkdir -p "$c" "$n"
  "$exe" compile tests/Lib.lean Lib --native --olean="$n/Lib.olean" > /dev/null 2>&1 || { bad "chain: Lean fails on Lib"; return 1; }
  machine compile tests/Lib.lean Lib --olean="$c/Lib.olean" > /dev/null 2> "$out/chain.lib.err" ||
    { bad "chain: the machine fails on Lib"; tail -5 "$out/chain.lib.err"; return 1; }
  found=$(python3 -I tests/oleans.py "$n/Lib.olean" "$c/Lib.olean") || { bad "chain: Lib differs: $found"; return 1; }
  # Names may also differ in their numbers alone, with `--renumbered`: see the README.
  local r="$out/renumber" k
  python3 -I tests/renumber.py "$n/Lib.olean" "$r" || { bad "renumbered: no files"; return 1; }
  python3 -I tests/oleans.py --renumbered "$n/Lib.olean" "$r/renumbered/Lib.olean" > /dev/null &&
    ! python3 -I tests/oleans.py "$n/Lib.olean" "$r/renumbered/Lib.olean" > /dev/null ||
    { bad "renumbered: a renumbered name is not told apart"; return 1; }
  for k in merged literal; do
    ! python3 -I tests/oleans.py --renumbered "$n/Lib.olean" "$r/$k/Lib.olean" > /dev/null ||
      { bad "renumbered: $k taken for the same"; return 1; }
  done
  ok "renumbered: a renumbered name is the same only with --renumbered, two names made one and a changed number are not"
  LEAN_PATH="$n" "$exe" compile tests/UsesLib.lean UsesLib --native --olean="$n/UsesLib.olean" > "$out/chain.native" 2>&1 &&
    test -s "$out/chain.native" || { bad "chain: Lean fails on UsesLib"; return 1; }
  LEAN_PATH="$c" machine compile tests/UsesLib.lean UsesLib --olean="$out/chain.machine.olean" > "$out/chain.machine" 2> "$out/chain.err" ||
    { bad "chain: the machine fails on UsesLib"; tail -5 "$out/chain.err"; return 1; }
  cmp "$out/chain.native" "$out/chain.machine" || { bad "chain: UsesLib differs from Lean"; return 1; }
  found=$(python3 -I tests/oleans.py "$n/UsesLib.olean" "$out/chain.machine.olean") ||
    { bad "chain: UsesLib's compiled module differs: $found"; return 1; }
  ok "chain: UsesLib, on what the machine wrote for Lib, the same as Lean, $found"
  LEAN_PATH="$c" "$exe" compile tests/UsesLib.lean UsesLib --native > "$out/chain.stock" 2>&1
  cmp "$out/chain.native" "$out/chain.stock" || { bad "chain: Lean does not take the machine's Lib"; return 1; }
  ok "chain: Lean takes the machine's Lib"
  LEAN_PATH="$c" "$check" "$out/chain.machine" Init Lib > "$out/chain.check" 2>&1 ||
    { bad "chain: rejected"; cat "$out/chain.check"; return 1; }
  ok "chain: $(cat "$out/chain.check")"
  LEAN_PATH="$c" same chain compile tests/UsesLib.lean UsesLib
}

# A project built module by module, each after those it imports and from what was compiled for
# them, as with Lean itself. Lean's kernel must accept each module.
project() { # NAME OPTIONS...
  local name=$1 m i imports found; shift
  "$exe" build tests/project Proj.Top --out="$out/$name.lean" --native --jobs=2 > "$out/$name.lean.log" 2>&1 ||
    { bad "$name: Lean fails"; cat "$out/$name.lean.log"; return 1; }
  (ulimit -s unlimited; "$exe" build tests/project Proj.Top --out="$out/$name" "$@" --jobs=2) > "$out/$name.log" 2>&1 ||
    { bad "$name: not built"; cat "$out/$name.log"; return 1; }
  for m in Base:Init Left:Proj.Base Right:Proj.Base Top:Proj.Left,Proj.Right; do
    imports=${m#*:}; m=${m%%:*}
    cmp "$out/$name.lean/Proj/$m.out" "$out/$name/Proj/$m.out" || { bad "$name: $m differs from Lean"; return 1; }
    found=$(python3 -I tests/oleans.py "$out/$name.lean/Proj/$m.olean" "$out/$name/Proj/$m.olean") ||
      { bad "$name: $m's compiled module differs: $found"; return 1; }
    LEAN_PATH="$out/$name" "$check" "$out/$name/Proj/$m.out" ${imports//,/ } > "$out/$name.check" 2>&1 ||
      { bad "$name: $m rejected"; cat "$out/$name.check"; return 1; }
  done
  ok "$name: 4 modules, the same as Lean, $(grep -oE '^ok: Proj.Top, [0-9]+ ms' "$out/$name.log" | cut -d' ' -f3-) for the last"
}

# The machine in Rust reads imported files only where it uses them. With a damaged one it must stop
# with an error that names the file, and leave no files behind, or else not have used that part.
corrupted() {
  local d="$out/corrupt" k name n=0 unused="" code; mkdir -p "$d/kinds"
  cp "$out/Lib.olean" "$d/Lib.olean"
  LEAN_PATH="$d" "$exe" compile tests/UsesLib.lean UsesLib --image="$d/img" 2> "$d/img.err" || { bad "corrupted: no image"; return 1; }
  "$rust" "$d/img" tests/UsesLib.lean UsesLib --olean="$d/good.olean" > "$d/good" 2> "$d/good.err" || { bad "corrupted: the good file fails"; return 1; }
  python3 -I tests/corrupt.py "$out/Lib.olean" "$d/kinds" || { bad "corrupted: no damaged files"; return 1; }
  for k in "$d"/kinds/*; do
    name=${k##*/}; n=$((n + 1)); cp "$k" "$d/Lib.olean"
    timeout 60 "$rust" "$d/img" tests/UsesLib.lean UsesLib --olean="$d/out.olean" > "$d/out" 2> "$d/err"; code=$?
    if [ $code = 2 ] && grep -q "Lib.olean: " "$d/err" && noFiles "$d/out.olean"; then continue; fi
    if [ $code = 0 ] && [[ $name != start-* && $name != root-* ]] && cmp "$d/good" "$d/out" && sameFiles "$d/good.olean" "$d/out.olean" > /dev/null; then
      unused="$unused $name"; rm -f "$d"/out.*; continue
    fi
    bad "corrupted: $name, exit code $code: $(tail -1 "$d/err")"; return 1
  done
  ok "corrupted: $n kinds of damage, all noticed or not used:${unused:- all noticed}"
}

prints() { # PROGRAM OUTPUT
  local got; machine "$1" > "$out/$1.machine" 2> "$out/$1.err"; got=$(cat "$out/$1.machine")
  [ "$got" = "$2" ] && ok "$1: $got" || { bad "$1: printed '$got'"; cat "$out/$1.err"; return 1; }
  same "$1" "$1"
}

deadlocks() { # A real deadlock must not be taken for a dropped promise.
  if machine deadlock > "$out/deadlock.machine" 2> "$out/deadlock.err"; then bad "deadlock: finished"; return 1; fi
  grep -q 'trap .*deadlock' "$out/deadlock.err" && ok "deadlock: trapped" || { bad "deadlock: no trap"; return 1; }
  same deadlock deadlock
}

# The machine's kernel must say the same as Lean's own about real declarations, and about wrong ones
# made from them.
kernels() {
  local m="Init.Prelude Init.Core Init.Data.List.Lemmas Lean.Expr Lean.Syntax Lean.Environment Lean.Meta.Basic" o
  for o in "" --wrong; do
    "$exe" kernel $o $m > "$out/kernel$o" 2>&1 || { bad "kernel $o"; tail -12 "$out/kernel$o"; return 1; }
    ok "kernel $o: $(tail -1 "$out/kernel$o")"
  done
}

# The first part of the prelude, up to an empty line after the order of numbers.
n=$(awk 'seen && /^$/ {print NR; exit} /^instance Nat.decLe /{seen=1}' "$prelude")
{ head -n "$n" "$prelude"; cat tests/Terms.lean; } > "$out/Terms.lean"

# A module that the program does not contain, compiled by Lean.
lean="$(lake env lean --print-prefix)/bin/lean"
"$lean" -o "$out/Lib.olean" tests/Lib.lean || exit 1
export LEAN_PATH="$out"

# Each operation on its own, on many arguments.
"$exe" prims "$out/prims" > /dev/null && prims=$("$rust" --prims "$out/prims") && ok "operations: $prims" ||
  bad "operations: $prims"

# Each job runs in a process of its own, so failures are collected in a file.
run() {
  while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-3}" ]; do wait -n; done
  { "$@" || echo "$*" >> "$out/failures"; } &
}
run translated fib=20 mix=20000 sieve=20000 sort=3000 strings=20000 trees=8 table=5000 closures=3000 tasks=50 refs=100 stuck=0
run compare prelude "$prelude" Init.Prelude
run compare terms "$out/Terms.lean" Terms
run compare imports tests/Imports.lean Imports Init
run compare library tests/UsesLib.lean UsesLib Init Lib
run compare lib tests/Lib.lean tests.Lib Init
run chain
# The host's answers to requests for files, as recorded: the machine finds what Lean finds.
reads() {
  printf '%s\n' tests/Lib.lean tests tests/Missing.txt tests/project/Proj/data/note.txt > "$out/reads.in"
  python3 -I - "$out/reads.in" > "$out/reads.record" <<'END'
import json, os, sys
for p in open(sys.argv[1]).read().split():
    r = {"path": p}
    if os.path.isdir(p): r["dir"] = True
    elif os.path.isfile(p): r["text"] = open(p, encoding="utf-8").read()
    print(json.dumps(r))
END
  "$exe" reads "$out/reads.in" --native > "$out/reads.native" 2>/dev/null || { bad "reads: Lean fails"; return 1; }
  machine reads "$out/reads.in" --answers="$out/reads.record" > "$out/reads.machine" 2> "$out/reads.err" ||
    { bad "reads: the machine fails"; tail -3 "$out/reads.err"; return 1; }
  cmp -s "$out/reads.native" "$out/reads.machine" || { bad "reads: not what Lean finds"; diff "$out/reads.native" "$out/reads.machine"; return 1; }
  # Without answers, there are no files.
  machine reads "$out/reads.in" > "$out/reads.none" 2> /dev/null
  [ "$(grep -c 'no such file' "$out/reads.none")" = 4 ] || { bad "reads: files without answers"; cat "$out/reads.none"; return 1; }
  ok "reads: what Lean finds, from the answers recorded, and nothing without"
}
run reads
# The sandbox ends the program at each call that it does not allow, and a compiler in it does the same.
sandboxed() {
  local c code p
  for c in open socket exec fork; do
    "$rust" --sandbox=require --sandbox-test=$c > "$out/sandbox.$c" 2>&1; code=$?
    [ "$code" = 159 ] || { bad "sandbox: $c not stopped ($code): $(cat "$out/sandbox.$c")"; return 1; }
  done
  "$exe" compile tests/Lib.lean Lib --image="$out/sandbox.img" 2> /dev/null || { bad "sandbox: no image"; return 1; }
  for p in free sandbox; do
    local opt=(); [ $p = sandbox ] && opt=(--sandbox=require)
    (ulimit -s unlimited; timeout 1800 "$rust" "$out/sandbox.img" tests/Lib.lean Lib --olean="$out/$p.olean" "${opt[@]}") \
      > "$out/$p.out" 2> "$out/$p.err" || { bad "sandbox: $p: fails"; tail -3 "$out/$p.err"; return 1; }
  done
  rm "$out/sandbox.img"
  grep -q '^sandbox: namespaces and an empty root, system calls filtered$' "$out/sandbox.err" ||
    { bad "sandbox: not all of it"; grep sandbox: "$out/sandbox.err"; return 1; }
  # What the program would remove, the host removes.
  python3 -I - "$out/sandbox.err" <<'END'
import os, re, sys
b = open(sys.argv[1], "rb").read()
for m in re.finditer(rb"\x01remove (\d+)\n", b):
    os.remove(b[m.end():m.end() + int(m.group(1))].decode())
END
  cmp -s "$out/free.out" "$out/sandbox.out" && sameFiles "$out/free.olean" "$out/sandbox.olean" > /dev/null ||
    { bad "sandbox: not the same as without"; return 1; }
  ok "sandbox: opening files, sockets, programs and forks end the program, and Lib compiles the same in it"
}
run sandboxed
run corrupted
run project project --machine="$PWD/$rust"
run rejected tests/Wrong.lean Wrong 4:38
run rejected tests/Wrong2.lean Wrong2 2:48
run prints streams "a1 a2; b1 b2"
run prints promises "(some 7) none"
run deadlocks
run kernels
wait
test -e "$out/failures" && failed=1

# What `lean -o` wrote for a module that is not part of the program is what the machine wrote too.
if test -e "$out/lib.machine.olean"; then
  cmp "$out/Lib.olean" "$out/lib.machine.olean" && ok "lib: the same as lean -o" || bad "lib: not the same as lean -o"
fi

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
  if "$check" "$out/forged" > "$out/forged.out" 2>&1; then bad "forged: accepted"
  elif grep -q 'rejected by the kernel' "$out/forged.out"; then ok "forged: $(head -1 "$out/forged.out")"
  else bad "forged: rejected for another reason"; cat "$out/forged.out"; fi
fi
exit $failed
