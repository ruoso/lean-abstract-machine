#!/bin/sh
# Usage: scripts/package.sh OUT
#
# Makes OUT/NAME.tar.zst, a release of the programs that Lake uses in place of `lean`, from what the
# build and tests/compiler.sh made, and prints its path. NAME says the version of this project and of
# Lean that the programs were made from: they only work with that Lean, which elan installs. In it:
#
#   bin/lean-machine-host, bin/lean-machine-check
#   compiler/lean-machine-compiler, compiler/functions
#   scripts/sysroot.sh, scripts/apparmor.sh, lean-toolchain, README.md, LICENSE, LICENSE.Lean4Lean
#
# After unpacking, scripts/sysroot.sh DIR makes a toolchain, as in a checkout.
set -eu
[ $# = 1 ] || { echo "usage: $0 OUT" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd)
version=$(cd "$here" && git describe --tags --always --dirty)
lean=$(sed 's/.*://' "$here/lean-toolchain")
name=lean-machine-$version-lean-$lean-linux-$(uname -m)
mkdir -p "$1"
out=$(cd "$1" && pwd)
dir=$out/$name
rm -rf "$dir"
mkdir -p "$dir/bin" "$dir/compiler" "$dir/scripts"
for p in "$here/.lake/build/bin/lean-machine-host" "$here/.lake/build/bin/lean-machine-check" \
    "$here/rust/target/compiler/target/release/lean-machine-compiler" "$here/rust/target/compiler/functions"; do
  [ -e "$p" ] || { echo "$0: $p is not built" >&2; exit 1; }
done
cp "$here/.lake/build/bin/lean-machine-host" "$here/.lake/build/bin/lean-machine-check" "$dir/bin/"
cp "$here/rust/target/compiler/target/release/lean-machine-compiler" "$here/rust/target/compiler/functions" "$dir/compiler/"
# Without the tables for debuggers, which are most of their size.
strip "$dir/bin/"* "$dir/compiler/lean-machine-compiler"
cp "$here/scripts/sysroot.sh" "$here/scripts/apparmor.sh" "$dir/scripts/"
cp "$here/lean-toolchain" "$here/README.md" "$dir/"
cp "$here/LICENSE" "$dir/"
# The machine's kernel is Lean4Lean's, under its own license.
cp "$here/Lean4Lean/LICENSE" "$dir/LICENSE.Lean4Lean"
tar -C "$out" -cf - "$name" | zstd -q -T0 -12 -o "$out/$name.tar.zst" -f
rm -rf "$dir"
echo "$out/$name.tar.zst"
