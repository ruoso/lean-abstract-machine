#!/bin/bash
# Translates all of Lean's compiler to Rust, builds it, and compiles files with it. It must write
# the same as the machine, which tests/run.sh compares with Lean. With one thread at a time, it must
# also allocate as much. With many, the order changes from run to run, so it compiles each file
# REPEAT times.
# A full build takes about 25 minutes with 12 jobs, 12 GB of memory, and 4 GB of disk space in rust/target.
# BUILD_JOBS sets how many crates to build at a time, and JOBS how many files to compile.
set -u
cd "$(dirname "$0")/.."
lake build leanmachine LeanMachine || exit 1
(cd rust && cargo build --release -j "${BUILD_JOBS:-$(nproc)}") || exit 1
exe=.lake/build/bin/leanmachine
rust=rust/target/release/lean-machine
dir=$PWD/rust/target/compiler
compiled=$dir/target/release/program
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
(cd "$dir" && cargo build --release --offline -q -j "${BUILD_JOBS:-$(nproc)}") || { echo "FAILED: build"; exit 1; }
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

run() {
  while [ "$(jobs -rp | wc -l)" -ge "${JOBS:-3}" ]; do wait -n; done
  { try "$@" || echo "$*" >> "$out/failures"; } &
}
run "$prelude" Init.Prelude 0
run tests/Imports.lean Imports 0
run tests/UsesLib.lean UsesLib 0
LEAN_PATH="$out/chain" run tests/UsesLib.lean UsesLib 0 chain
run tests/Wrong.lean Wrong 1
run tests/Wrong2.lean Wrong2 1
wait
if [ -e "$out/chain.compiled" ] && [ -e "$out/UsesLib.compiled" ]; then
  cmp "$out/UsesLib.compiled" "$out/chain.compiled" && sameFiles "$out/UsesLib.compiled.olean" "$out/chain.compiled.olean" &&
    echo "ok: chain: UsesLib, on what the translated compiler wrote for Lib, the same as on Lean's" ||
    { echo "FAILED: chain: UsesLib differs on the translated compiler's Lib"; echo chain >> "$out/failures"; }
fi
test ! -e "$out/failures"
