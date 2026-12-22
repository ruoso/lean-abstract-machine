#!/bin/sh
# Usage: scripts/sysroot.sh DIR [--threads=N] [--jobs=N] [--read=DIR]... [--sandbox=MODE]
#
# Makes DIR a Lean toolchain like the one that `lean` is from, but whose `lean` compiles each file
# with the abstract machine: with `lean-machine-host`, and the compiler translated to Rust in
# rust/target/compiler. Then
#
#     LEAN_SYSROOT=DIR LAKE_OVERRIDE_LEAN=true lake build
#
# builds a project with it. Lake still runs on the host, and so does the code of the lakefile. The
# other programs of the toolchain are Lean's. With --threads=N, each file is compiled with up to N
# threads. Lake compiles as many files at a time as there are processors, and has no option to
# compile fewer; with --jobs=N, at most N of them run on the machine at a time, and the others wait.
#
# A file can read other files than its imports only in the directories that --read names, such as
# the project's own: include_str does, and some linters. Without it, it can read none. Each runs in
# a sandbox (see docs/SPEC.md); with --sandbox=best in what the system allows, or none with
# --sandbox=off.
set -eu
[ $# -ge 1 ] || { echo "usage: $0 DIR [--threads=N] [--jobs=N] [--read=DIR]... [--sandbox=MODE]" >&2; exit 2; }
out=$1
shift
threads= jobs= reads= sandbox=
for a in "$@"; do
  case $a in
    --threads=*) threads=$a;;
    --sandbox=off|--sandbox=best|--sandbox=require) sandbox=" $a";;
    --read=*) d=${a#--read=}; [ -d "$d" ] || { echo "$0: $d is not a directory" >&2; exit 2; }
      reads="$reads '--read=$(cd "$d" && pwd)'";;
    --jobs=*) jobs=${a#--jobs=};;
    *) echo "$0: unknown option $a" >&2; exit 2;;
  esac
done
here=$(cd "$(dirname "$0")/.." && pwd)
# In a release, the programs are in bin and compiler; in a checkout, where the build puts them.
if [ -x "$here/bin/lean-machine-host" ]; then
  host=$here/bin/lean-machine-host compiler=$here/compiler
else
  host=$here/.lake/build/bin/lean-machine-host compiler=$here/rust/target/compiler
fi
# The Lean that the programs were made from, which lean-toolchain names, wherever this runs.
real=$(cd "$here" && lean --print-prefix)
[ -x "$real/bin/lean" ] || { echo "$0: no Lean toolchain at $real" >&2; exit 1; }
mkdir -p "$out/bin"
out=$(cd "$out" && pwd)
for f in "$real"/*; do
  [ "${f##*/}" = bin ] || ln -sfn "$f" "$out/"
done
for f in "$real"/bin/*; do
  [ "${f##*/}" = lean ] || ln -sfn "$f" "$out/bin/"
done
cat > "$out/bin/lean" <<END
#!/bin/sh
# Made by $here/scripts/sysroot.sh: Lean's own lean only says what it is.
case "\${1:-}" in
  --print-prefix) echo "$out"; exit 0;;
  --githash|--version|-v|--print-libdir|--features) exec "$real/bin/lean" "\$@";;
esac
ulimit -s unlimited
END
if [ -n "$jobs" ]; then
  # Each run holds the lock of one of N files while it runs: the descriptor goes with exec.
  mkdir -p "$out/jobs"
  cat >> "$out/bin/lean" <<END
while :; do
  for i in \$(seq $jobs); do
    exec 9>"$out/jobs/\$i"
    flock -n 9 && break 2
  done
  sleep 1
done
END
fi
cat >> "$out/bin/lean" <<END
exec "$host" --compiler="$compiler" $threads$reads$sandbox "\$@"
END
chmod +x "$out/bin/lean"
