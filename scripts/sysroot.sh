#!/bin/sh
# Usage: scripts/sysroot.sh DIR [--threads=N] [--jobs=N]
#
# Makes DIR a Lean toolchain like the one that `lean` is from, but whose `lean` compiles each file
# with the abstract machine: with `leanmachine lean`, and the compiler translated to Rust in
# rust/target/compiler. Then
#
#     LEAN_SYSROOT=DIR LAKE_OVERRIDE_LEAN=true lake build
#
# builds a project with it. Lake still runs on the host, and so does the code of the lakefile. The
# other programs of the toolchain are Lean's. With --threads=N, each file is compiled with up to N
# threads. Lake compiles as many files at a time as there are processors, and has no option to
# compile fewer; with --jobs=N, at most N of them run on the machine at a time, and the others wait.
set -eu
[ $# -ge 1 ] || { echo "usage: $0 DIR [--threads=N] [--jobs=N]" >&2; exit 2; }
out=$1
shift
threads= jobs=
for a in "$@"; do
  case $a in
    --threads=*) threads=$a;;
    --jobs=*) jobs=${a#--jobs=};;
    *) echo "$0: unknown option $a" >&2; exit 2;;
  esac
done
here=$(cd "$(dirname "$0")/.." && pwd)
real=$(lean --print-prefix)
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
exec "$here/.lake/build/bin/leanmachine" lean --compiler="$here/rust/target/compiler" $threads "\$@"
END
chmod +x "$out/bin/lean"
