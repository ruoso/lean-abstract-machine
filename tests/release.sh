#!/bin/bash
# Usage: tests/release.sh ARCHIVE
#
# Unpacks a release that scripts/package.sh made, somewhere else than this checkout, makes a
# toolchain with it, and has Lake build tests/project with it. The files must be the same as Lean's,
# and lean-machine-check must accept the exports. Takes a few minutes.
set -u
cd "$(dirname "$0")/.."
[ $# = 1 ] || { echo "usage: $0 ARCHIVE" >&2; exit 2; }
archive=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
bad() { echo "FAILED: release: $1"; exit 1; }
zstd -dc "$archive" | tar -C "$out" -xf - || bad "cannot unpack"
rel=$(echo "$out"/lean-machine-*)
[ -x "$rel/bin/lean-machine-host" ] && [ -x "$rel/compiler/lean-machine-compiler" ] || bad "programs missing"
# Where user namespaces need a profile, as on Ubuntu: install the release's own, as its users would.
if [ "${LEAN_MACHINE_APPARMOR:-}" = 1 ]; then
  sh "$rel/scripts/apparmor.sh" | sudo tee /etc/apparmor.d/lean-machine-release > /dev/null &&
    sudo apparmor_parser -r /etc/apparmor.d/lean-machine-release || bad "the AppArmor profile is not accepted"
fi
cp -r tests/project "$out/lean"; cp -r tests/project "$out/machine"
cp lean-toolchain "$out/lean/"; cp lean-toolchain "$out/machine/"
echo secret > "$out/secret.txt"
for p in lean machine; do ln -s ../../../secret.txt "$out/$p/Proj/data/link.txt"; done
# From another directory, so that nothing of the checkout is used.
(cd / && sh "$rel/scripts/sysroot.sh" "$out/toolchain" --read="$out/machine") > "$out/sysroot.log" 2>&1 ||
  { cat "$out/sysroot.log"; bad "no toolchain"; }
grep -q "$rel/bin/lean-machine-host" "$out/toolchain/bin/lean" || bad "the toolchain does not use the release"
(cd "$out/lean" && lake build) > "$out/lean.log" 2>&1 || { cat "$out/lean.log"; bad "Lean fails"; }
(cd "$out/machine" && LEAN_SYSROOT="$out/toolchain" LAKE_OVERRIDE_LEAN=true lake build) > "$out/machine.log" 2>&1 ||
  { cat "$out/machine.log"; bad "not built"; }
# The host requires the sandbox, so the build above ran in it; and it reads only in the project.
[ "$(grep -cF 'Escape.lean:' "$out/machine.log")" = 2 ] && ! grep -F 'Escape.lean:' "$out/machine.log" | grep -qv refused ||
  bad "the release reads the file outside the project"
n=0
for f in $(cd "$out/lean/.lake/build" && find . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir' -o -name '*.ir.sig' -o -name '*.c' \) | sort); do
  cmp -s "$out/lean/.lake/build/$f" "$out/machine/.lake/build/$f" || bad "${f#./} differs from Lean's"
  n=$((n + 1))
done
[ "$n" -gt 0 ] || bad "no files"
for m in Base:Init Left:Proj.Base Right:Proj.Base Top:Proj.Left,Proj.Right Options:Proj.Base InitOption:Lean Reads:Init Escape:Init; do
  f="$out/machine/.lake/build/lib/lean/Proj/${m%%:*}.ndjson"; m=${m#*:}
  LEAN_PATH="$out/machine/.lake/build/lib/lean" "$rel/bin/lean-machine-check" "$f" ${m//,/ } > "$out/check" 2>&1 ||
    { cat "$out/check"; bad "${f##*/} rejected"; }
done
echo "ok: release: $(basename "$archive"), $(du -h "$archive" | cut -f1); the test project built with it, the same $n files as Lean, exports accepted"
