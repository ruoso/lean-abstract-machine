#!/bin/bash
# check-build.sh PROJECT [JOBS]: gives every export for proof checkers that Lake wrote with the
# machine, in PROJECT and its packages (the `.ndjson` files next to the `.olean` ones), to Lean's
# own kernel, JOBS at a time (default 4). Each is checked against the modules it imports, as the
# machine compiled them, or as they were downloaded. Prints totals, the axioms used, and every module
# rejected; fails if any is.
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "${1:?usage: $0 PROJECT [JOBS]}" && pwd); jobs=${2:-4}
# The project and its packages: where the manifest says, for one given by its path, or else in
# .lake/packages.
dirs=$(python3 -I - "$root" <<'END'
import json, os, sys
root = sys.argv[1]
print(root)
try: packages = json.load(open(os.path.join(root, "lake-manifest.json")))["packages"]
except (OSError, KeyError, ValueError): packages = []
for p in packages:
    d = p.get("dir") if p.get("type") == "path" else None
    print(os.path.realpath(os.path.join(root, d) if d else os.path.join(root, ".lake", "packages", p["name"])))
END
)
builds=(); while read -r d; do [ -d "$d/.lake/build/lib/lean" ] && builds+=("$d/.lake/build/lib/lean"); done <<< "$dirs"
libs=$(printf '%s\n' "${builds[@]}" | paste -sd:)
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
one() { # EXPORT: the source is where the package keeps it, next to `.lake`
  local f=$1 lib=${1%%/.lake/build/lib/lean/*} rel=${1#*/.lake/build/lib/lean/}
  local src=$lib/${rel%.ndjson}.lean key=${rel%.ndjson} imports
  [ -e "$src" ] || { echo "$key: no source at $src" > "$out/${key//\//.}.bad"; return; }
  # The imports are in the header: after comments, which nest, and `module`, before anything else.
  imports=$(awk '
    function depth(l,  o, c) { o = gsub(/\/-/, "", l); c = gsub(/-\//, "", l); return o - c }
    d > 0 { d += depth($0); next }
    /^[ \t]*$/ || /^[ \t]*--/ || /^(module|prelude)[ \t]*(--.*)?$/ { next }
    /^[ \t]*\/-/ { d = depth($0); next }
    /^(public |private )?(meta )?import / { sub(/--.*/, ""); print $NF; next }
    { exit }' "$src")
  # Every module imports `Init` unless it says `prelude`.
  grep -qE '^prelude[ \t]*(--.*)?$' "$src" || imports="Init $imports"
  local log=$out/${key//\//.}
  if LEAN_PATH="$libs" "$here/.lake/build/bin/lean-machine-check" "$f" $imports > "$log.ok" 2>&1; then :
  elif tail -1 "$log.ok" | grep -q 'nothing to check'; then mv "$log.ok" "$log.empty"
  else mv "$log.ok" "$log.bad"; fi
}
export -f one; export here libs out
find "${builds[@]}" -name '*.ndjson' 2>/dev/null |
  sort | xargs -P "$jobs" -I{} bash -c 'one "$@"' _ {}
for f in "$out"/*.bad; do [ -e "$f" ] && { echo "rejected: ${f##*/}"; tail -3 "$f"; }; done
cat "$out"/*.ok 2>/dev/null | awk '
  /declarations checked/ { m++; d += $1; s += $5; a = $0; sub(/.*axioms: /, "", a); if (a != "#[]") ax[a]++ }
  END { printf "%d modules accepted, %d declarations checked, %d unsafe or partial ones skipped\n", m, d, s
        for (k in ax) printf "axioms %s: %d modules\n", k, ax[k] }'
echo "$(ls "$out" | grep -c '\.empty$') with no declarations to check, $(ls "$out" | grep -c '\.bad$') rejected"
! ls "$out" | grep -q '\.bad$'
