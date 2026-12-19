#!/bin/bash
# Translates all of Lean's compiler to Rust, builds it, and runs Lean's initialization, which
# must print the same and allocate as much as on the machine. Takes about ten minutes with 16
# threads, 9 GB of memory and 2 GB of disk space in rust/target. JOBS sets how many to use.
set -u
cd "$(dirname "$0")/.."
lake build leanmachine LeanMachine || exit 1
(cd rust && cargo build --release -j "${JOBS:-$(nproc)}") || exit 1
exe=.lake/build/bin/leanmachine
dir=$PWD/rust/target/compiler
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$dir"
lean() { (ulimit -s unlimited; "$exe" "$@") 2> "$out/err" || { cat "$out/err"; exit 1; }; }
lean hello --rust="$dir"
grep -E "crates|written" "$out/err"
lean hello --image="$out/hello.img"
start=$SECONDS
(cd "$dir" && cargo build --release --offline -q -j "${JOBS:-$(nproc)}") || { echo "FAILED: build"; exit 1; }
echo "built in $((SECONDS - start)) s, $(du -h "$dir/target/release/program" | cut -f1)"
"$dir/target/release/program" > "$out/compiled" 2> "$out/compiled.err" || { echo "FAILED:"; tail -3 "$out/compiled.err"; exit 1; }
rust/target/release/lean-machine "$out/hello.img" > "$out/interpreted" 2> "$out/interpreted.err" || exit 1
cmp "$out/compiled" "$out/interpreted" || { echo "FAILED: prints something else"; exit 1; }
a=$(tail -1 "$out/compiled.err"); b=$(tail -1 "$out/interpreted.err")
[ "$a" = "$b" ] || { echo "FAILED: $a, but on the machine: $b"; exit 1; }
echo "ok: the same, $a"
