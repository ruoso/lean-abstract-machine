#!/bin/bash
# Translates all of Lean's compiler to Rust, builds it, and compiles files with it. It must write
# the same as the machine, which tests/run.sh compares with Lean. With one thread at a time, it must
# also allocate as much. With many, the order changes from run to run, so it compiles each file
# REPEAT times.
# A full build takes about 25 minutes with 12 jobs, 12 GB of memory, and 4 GB of disk space in rust/target.
# BUILD_JOBS sets how many crates to build at a time, and JOBS how many files to compile.
# COMPILER_RUSTFLAGS, if set, replaces the flags of the compiler's build, as for a release with the
# profile from scripts/pgo.sh.
set -u
cd "$(dirname "$0")/.."
lake build lean-machine-dev lean-machine-host lean-machine-check LeanMachine || exit 1
(cd rust && cargo build --release -j "${BUILD_JOBS:-$(nproc)}") || exit 1
exe=.lake/build/bin/lean-machine-dev
check=.lake/build/bin/lean-machine-check
rust=rust/target/release/lean-machine-interp
dir=$PWD/rust/target/compiler
compiled=$dir/target/release/lean-machine-compiler
prelude="$(lake env lean --print-prefix)/src/lean/Init/Prelude.lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$dir"
lean() { (ulimit -s unlimited; "$exe" "$@"); }

# The files that Lean writes for a compiled module, next to the .olean file. Two runs must write the
# same files with the same bytes.
parts=(.olean .olean.server .olean.private .ir.sig .ir)
sameFiles() { # A B: paths that end in .olean
  local p a b
  for p in "${parts[@]}"; do
    a=${1%.olean}$p; b=${2%.olean}$p
    if [ -e "$a" ] || [ -e "$b" ]; then cmp "$a" "$b" || return 1; fi
  done
}

lean compile tests/Imports.lean Imports --rust="$dir" 2> "$out/err" || { cat "$out/err"; exit 1; }
grep -E "crates|written" "$out/err"
start=$SECONDS
flags=()
[ -n "${COMPILER_RUSTFLAGS:-}" ] && flags=(env RUSTFLAGS="$COMPILER_RUSTFLAGS")
(cd "$dir" && "${flags[@]}" cargo build --release --offline -q -j "${BUILD_JOBS:-$(nproc)}") || { echo "FAILED: build"; exit 1; }
echo "built in $((SECONDS - start)) s, $(du -h "$compiled" | cut -f1)"

"$(lake env lean --print-prefix)/bin/lean" -o "$out/Lib.olean" tests/Lib.lean || exit 1
export LEAN_PATH="$out"

try() { # FILE MODULE EXITCODE [NAME]
  local n=${4:-$2} a b code
  bad() { echo "FAILED: $n: $1"; return 1; }
  lean compile "$1" "$2" --args="$out/$n.args" 2> "$out/$n.err" || { bad "no arguments"; cat "$out/$n.err"; return 1; }
  timeout 1800 "$compiled" --threads=1 --args="$out/$n.args" --olean="$out/$n.compiled.olean" "$1" "$2" \
    > "$out/$n.compiled" 2> "$out/$n.compiled.err"; code=$?
  [ $code = "$3" ] || { bad "exit code $code"; tail -3 "$out/$n.compiled.err"; return 1; }
  lean compile "$1" "$2" --image="$out/$n.img" 2> "$out/$n.err" || { bad "no image"; return 1; }
  timeout 1800 "$rust" "$out/$n.img" "$1" "$2" --olean="$out/$n.machine.olean" > "$out/$n.machine" 2> "$out/$n.machine.err"; code=$?
  rm "$out/$n.img"
  [ $code = "$3" ] || { bad "exit code $code on the machine"; return 1; }
  [ -s "$out/$n.machine" ] && cmp "$out/$n.machine" "$out/$n.compiled" || { bad "writes something else"; return 1; }
  sameFiles "$out/$n.machine.olean" "$out/$n.compiled.olean" || { bad "writes another compiled module"; return 1; }
  if [ "$3" = 0 ]; then [ -e "$out/$n.compiled.olean" ] || { bad "no compiled module"; return 1; }
  elif [ -e "$out/$n.compiled.olean" ]; then bad "a compiled module, after an error"; return 1; fi
  a=$(tail -1 "$out/$n.compiled.err"); b=$(tail -1 "$out/$n.machine.err")
  [ "$a" = "$b" ] || { bad "$a, but on the machine: $b"; return 1; }
  local i
  for ((i = 1; i <= ${REPEAT:-5}; i++)); do
    timeout 1800 "$compiled" --args="$out/$n.args" --olean="$out/$n.parallel.olean" "$1" "$2" \
      > "$out/$n.parallel" 2> "$out/$n.parallel.err"; code=$?
    [ $code = "$3" ] || { bad "exit code $code with many threads, run $i"; tail -3 "$out/$n.parallel.err"; return 1; }
    cmp "$out/$n.compiled" "$out/$n.parallel" || { bad "writes something else with many threads, run $i"; return 1; }
    sameFiles "$out/$n.compiled.olean" "$out/$n.parallel.olean" ||
      { bad "writes another compiled module with many threads, run $i"; return 1; }
  done
  echo "ok: $n: the same compiled, $(wc -l < "$out/$n.compiled") lines, $a"
}
# A project built with the translated compiler alone: it compiles Lib, and then UsesLib, which
# imports what it wrote. That must come out as with Lean's Lib.
mkdir -p "$out/chain"
lean compile tests/Lib.lean Lib --args="$out/chain.lib.args" 2> "$out/chain.lib.err" &&
  timeout 1800 "$compiled" --args="$out/chain.lib.args" --olean="$out/chain/Lib.olean" tests/Lib.lean Lib \
    > /dev/null 2>> "$out/chain.lib.err" || { echo "FAILED: chain: Lib"; tail -3 "$out/chain.lib.err"; exit 1; }

# A project built module by module, each after those it imports and from what was compiled for
# them, as with Lean itself. Lean's kernel must accept each module.
project() { # NAME OPTIONS...
  local name=$1 m i imports found; shift
  bad() { echo "FAILED: $1"; return 1; }; ok() { echo "ok: $1"; }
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

run() {
  while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-3}" ]; do wait -n; done
  { try "$@" || echo "$*" >> "$out/failures"; } &
}
run "$prelude" Init.Prelude 0
run tests/Imports.lean Imports 0
run tests/UsesLib.lean UsesLib 0
LEAN_PATH="$out/chain" run tests/UsesLib.lean UsesLib 0 chain
run tests/Wrong.lean Wrong 1
run tests/UsesLean.lean UsesLean 0
run tests/Wrong2.lean Wrong2 1
wait
if [ -e "$out/chain.compiled" ] && [ -e "$out/UsesLib.compiled" ]; then
  cmp "$out/UsesLib.compiled" "$out/chain.compiled" && sameFiles "$out/UsesLib.compiled.olean" "$out/chain.compiled.olean" &&
    echo "ok: chain: UsesLib, on what the translated compiler wrote for Lib, the same as on Lean's" ||
    { echo "FAILED: chain: UsesLib differs on the translated compiler's Lib"; echo chain >> "$out/failures"; }
fi
# With a damaged import the program must stop with an error that names it, and leave no files.
damaged() {
  local d="$out/damaged" k code; mkdir -p "$d/kinds"; cp "$out/Lib.olean" "$d/Lib.olean"
  LEAN_PATH="$d" lean compile tests/UsesLib.lean UsesLib --args="$d/args" 2> "$d/err" && python3 -I tests/corrupt.py "$out/Lib.olean" "$d/kinds" ||
    { echo "FAILED: damaged: no files"; return 1; }
  for k in "$d"/kinds/*; do
    cp "$k" "$d/Lib.olean"
    timeout 60 "$compiled" --args="$d/args" --olean="$d/out.olean" tests/UsesLib.lean UsesLib > "$d/out" 2> "$d/err"; code=$?
    [ $code = 2 ] && grep -q "Lib.olean: " "$d/err" && [ -z "$(ls "$d" | grep '^out\.')" ] ||
      { echo "FAILED: damaged: ${k##*/}, exit code $code: $(tail -1 "$d/err")"; return 1; }
  done
  echo "ok: damaged: $(ls "$d/kinds" | wc -l) kinds of damage noticed"
}
damaged || echo damaged >> "$out/failures"
# The same with the files trusted (--trust-files), and with them copied, as when the addresses
# they were written for are taken.
others() {
  local n=UsesLean how
  [ -e "$out/$n.compiled" ] || return 0
  for how in trusted copied; do
    if [ $how = trusted ]; then
      timeout 1800 "$compiled" --trust-files --args="$out/$n.args" --olean="$out/$n.$how.olean" tests/UsesLean.lean UsesLean > "$out/$n.$how" 2> "$out/$n.$how.err"
    else
      LEAN_MACHINE_COPY_FILES=1 timeout 1800 "$compiled" --args="$out/$n.args" --olean="$out/$n.$how.olean" tests/UsesLean.lean UsesLean > "$out/$n.$how" 2> "$out/$n.$how.err"
    fi
    cmp "$out/$n.compiled" "$out/$n.$how" && sameFiles "$out/$n.compiled.olean" "$out/$n.$how.olean" ||
      { echo "FAILED: $n, files $how: not the same"; return 1; }
  done
  echo "ok: $n: the same with the files trusted, and copied"
}
others || echo others >> "$out/failures"
# All of Lean, compared with Lean itself here: tests/run.sh does not try it, as the machine in Lean
# would take too long.
if [ -e "$out/UsesLean.compiled" ]; then
  lean compile tests/UsesLean.lean UsesLean --native --olean="$out/UsesLean.native.olean" > "$out/UsesLean.native" 2> /dev/null
  if cmp "$out/UsesLean.native" "$out/UsesLean.compiled" &&
    found=$(python3 -I tests/oleans.py "$out/UsesLean.native.olean" "$out/UsesLean.compiled.olean") &&
    "$check" "$out/UsesLean.compiled" Lean > "$out/UsesLean.check" 2>&1; then
    echo "ok: UsesLean: the same as Lean, $found; $(cat "$out/UsesLean.check")"
  else echo "FAILED: UsesLean: not the same as Lean"; cat "$out/UsesLean.check"; echo UsesLean >> "$out/failures"; fi
fi
project project --program="$compiled" || echo project >> "$out/failures"
# Lake builds the project with Lean, and again with the machine in place of `lean`. Each file that
# Lean writes must be the same, and the exports for proof checkers must be accepted.
lakeBuild() {
  local d="$out/lake" f m n=0 found
  bad() { echo "FAILED: lake: $1"; return 1; }
  mkdir -p "$d"; cp -r tests/project "$d/lean"; cp -r tests/project "$d/machine"
  cp lean-toolchain "$d/lean/"; cp lean-toolchain "$d/machine/"
  # Outside the projects, which Proj/Escape.lean reads, directly and by a link in the project.
  echo secret > "$d/secret.txt"
  for p in lean machine; do ln -s ../../../secret.txt "$d/$p/Proj/data/link.txt"; done
  sh scripts/sysroot.sh "$d/toolchain" --read="$d/machine" > "$d/sysroot.log" 2>&1 || { bad "no toolchain"; cat "$d/sysroot.log"; return 1; }
  (cd "$d/lean" && lake build) > "$d/lean.log" 2>&1 || { bad "Lean fails"; cat "$d/lean.log"; return 1; }
  (cd "$d/machine" && LEAN_SYSROOT="$d/toolchain" LAKE_OVERRIDE_LEAN=true lake build) > "$d/machine.log" 2>&1 ||
    { bad "not built"; cat "$d/machine.log"; return 1; }
  for f in $(cd "$d/lean/.lake/build" && find . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir' -o -name '*.ir.sig' -o -name '*.c' \) | sort); do
    cmp -s "$d/lean/.lake/build/$f" "$d/machine/.lake/build/$f" || { bad "${f#./} differs from Lean's"; return 1; }
    n=$((n + 1))
  done
  [ "$n" -gt 0 ] || { bad "no files"; return 1; }
  # Lake shows the same messages as for Lean.
  local msg="(InitOption|Reads).lean:"
  grep -E "$msg" "$d/lean.log" | sed "s|$d/lean|DIR|g" > "$d/lean.msgs"
  grep -E "$msg" "$d/machine.log" | sed "s|$d/machine|DIR|g" > "$d/machine.msgs"
  [ -s "$d/lean.msgs" ] && cmp -s "$d/lean.msgs" "$d/machine.msgs" ||
    { bad "other messages than Lean's"; diff "$d/lean.msgs" "$d/machine.msgs"; return 1; }
  # Lean reads the file outside the project, and the machine does not.
  [ "$(grep -cF 'Escape.lean:' "$d/lean.log")" = 2 ] && ! grep -F 'Escape.lean:' "$d/lean.log" | grep -qv secret ||
    { bad "Lean does not read the file outside"; grep -F Escape.lean: "$d/lean.log"; return 1; }
  [ "$(grep -cF 'Escape.lean:' "$d/machine.log")" = 2 ] && ! grep -F 'Escape.lean:' "$d/machine.log" | grep -qv refused ||
    { bad "the machine reads the file outside"; grep -F Escape.lean: "$d/machine.log"; return 1; }
  # Each request is recorded, with its answer.
  local reads="$d/machine/.lake/build/lib/lean/Proj"
  python3 -I - "$reads/Reads.reads" "$reads/Escape.reads" "$d/machine" <<'END' || { bad "not the reads expected"; cat "$reads"/*.reads; return 1; }
import json, sys
reads, escape = ([json.loads(l) for l in open(p)] for p in sys.argv[1:3])
root = sys.argv[3]
seen = {r["path"]: r for r in reads}
assert seen[root + "/Proj/data/note.txt"]["text"] == "first line\nsecond line\n", seen
assert seen["Proj/data/note.txt"]["text"] == "first line\nsecond line\n", seen
assert seen["Proj/data"] == {"path": "Proj/data", "dir": True}, seen
assert seen["Proj/data/missing.txt"] == {"path": "Proj/data/missing.txt"}, seen
assert [r["path"] for r in escape] == ["../secret.txt", "Proj/data/link.txt"] and all(len(r) == 1 for r in escape), escape
END
  for m in Base:Init Left:Proj.Base Right:Proj.Base Top:Proj.Left,Proj.Right Options:Proj.Base InitOption:Lean Reads:Init Escape:Init; do
    f="$d/machine/.lake/build/lib/lean/Proj/${m%%:*}.ndjson"; m=${m#*:}
    LEAN_PATH="$d/machine/.lake/build/lib/lean" "$check" "$f" ${m//,/ } > "$d/check" 2>&1 ||
      { bad "${f##*/} rejected"; cat "$d/check"; return 1; }
  done
  echo "ok: lake: 8 modules, the same $n files as Lean, exports accepted, files read only in the project"
}
lakeBuild || echo lake >> "$out/failures"
test ! -e "$out/failures"
