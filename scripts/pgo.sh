#!/bin/bash
# Usage: scripts/pgo.sh PROFILE
#
# Records where the translated compiler spends its time, for the build of a release to optimize by
# (profile-guided optimization): translates Lean's compiler to Rust as tests/compiler.sh does, builds
# it with counters, compiles Init.Prelude and tests/UsesLean.lean with that, and writes what the
# counters say to PROFILE. Then a build with
#
#   RUSTFLAGS="-C relocation-model=static -Cprofile-use=PROFILE"
#
# uses it; tests/compiler.sh takes these as COMPILER_RUSTFLAGS. The two builds must have the same
# settings of Cargo's profile (CARGO_PROFILE_RELEASE_LTO, say): these change the names of the
# functions, and LLVM does not use a profile of functions with other names. On Par, a file of 3000 lines that is
# not among these, this makes the compiler a third faster.
#
# Needs rustup's llvm-tools (`rustup component add llvm-tools`), for llvm-profdata, and the Lean
# build (lake build lean-machine-dev LeanMachine). The build with counters goes in
# rust/target/compiler-pgo and is removed after. BUILD_JOBS sets how many crates to build at a time.
set -eu
[ $# = 1 ] || { echo "usage: $0 PROFILE" >&2; exit 2; }
cd "$(dirname "$0")/.."
profile=$(realpath -m "$1")
exe=.lake/build/bin/lean-machine-dev
dir=$PWD/rust/target/compiler
build=$PWD/rust/target/compiler-pgo
sysroot=$(rustc --print sysroot)
profdata=$(find "$sysroot/lib/rustlib" -name llvm-profdata -type f | head -1)
[ -n "$profdata" ] || { echo "no llvm-profdata: rustup component add llvm-tools" >&2; exit 1; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean() { (ulimit -s unlimited; "$exe" "$@"); }

mkdir -p "$dir"
lean compile tests/Imports.lean Imports --rust="$dir" 2> "$out/err" || { cat "$out/err"; exit 1; }
rm -rf "$build"
# The relocation model is that of rust/target/compiler/.cargo/config.toml, which RUSTFLAGS replaces.
(cd "$dir" && CARGO_TARGET_DIR="$build" CARGO_PROFILE_RELEASE_INCREMENTAL=false \
  RUSTFLAGS="-C relocation-model=static -Cprofile-generate=$out/raw" \
  cargo build --release --offline -q -j "${BUILD_JOBS:-$(nproc)}")
compiled=$build/release/lean-machine-compiler

run() { # FILE MODULE
  lean compile "$1" "$2" --args="$out/$2.args" 2> "$out/$2.err" || { cat "$out/$2.err"; exit 1; }
  "$compiled" --threads=1 --args="$out/$2.args" --olean="$out/$2.olean" "$1" "$2" > /dev/null
  echo "recorded: $2"
}
run "$(lake env lean --print-prefix)/src/lean/Init/Prelude.lean" Init.Prelude
run tests/UsesLean.lean UsesLean

"$profdata" merge -o "$profile" "$out"/raw/*.profraw
rm -rf "$build"
echo "$profile"
