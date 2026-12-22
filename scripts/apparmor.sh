#!/bin/sh
# Usage: scripts/apparmor.sh
#
# Prints an AppArmor profile that lets the programs which run the machine have user namespaces, for
# systems that allow them only so, as Ubuntu does since 23.10. Without them, the sandbox cannot start
# (see "Limits" in the README). The profile names the programs where they are now, in a release or in
# this checkout; after moving them, make it again. To install it:
#
#   scripts/apparmor.sh | sudo tee /etc/apparmor.d/lean-machine
#   sudo apparmor_parser -r /etc/apparmor.d/lean-machine
#
# It confines nothing (`unconfined`, as Ubuntu's own profiles of this kind do): the programs confine
# themselves, with the namespaces it allows them, an empty root and a filter of system calls.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
# In a release, the compiler; in a checkout, where Cargo builds it and the interpreter, built yet or not.
if [ -d "$here/compiler" ]; then
  programs=compiler/lean-machine-compiler
else
  programs="rust/target/compiler/target/release/lean-machine-compiler rust/target/release/lean-machine-interp"
fi
n=0
echo "abi <abi/4.0>,"
echo "include <tunables/global>"
for p in $programs; do
  n=$((n + 1))
  cat <<END

profile lean-machine-$n "$here/$p" flags=(unconfined) {
  userns,
}
END
done
