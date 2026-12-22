#!/bin/bash
# compare-build.sh BUILT PREBUILT: compares what Lake built with the machine, in the build
# directory BUILT (a `.lake/build`), with another build's, such as Mathlib's prebuilt files: each
# compiled module the same byte for byte, the same in its values, the same but for the numbers of
# names (see the README), or else different; and its `.ilean` and `.c` files, byte for byte. Lake's
# hashes and traces follow from those, and the exports for proof checkers are the machine's own.
# Fails if any differs; files with nothing to compare with are only listed.
here=$(dirname "$0")/..
[ -d "$1" ] && [ -d "$2" ] || { echo "usage: $0 BUILT PREBUILT (build directories)"; exit 2; }
bytes=0 values=0 renumbered=0 differ=0 missing=0 files=0
while read -r f; do
  a="$2/$f" b="$1/$f"
  case "$f" in
    *.olean)
      if [ ! -e "$a" ]; then missing=$((missing+1)); echo "not in $2: $f"; continue; fi
      stem=${f%.olean} same=1
      for p in .olean .olean.server .olean.private .ir.sig .ir; do
        { [ -e "$2/$stem$p" ] || [ -e "$1/$stem$p" ]; } || continue
        cmp -s "$2/$stem$p" "$1/$stem$p" || same=0
      done
      if [ $same = 1 ]; then bytes=$((bytes+1))
      elif python3 -I "$here/tests/oleans.py" "$a" "$b" > /dev/null; then values=$((values+1))
      elif found=$(python3 -I "$here/tests/oleans.py" --renumbered "$a" "$b"); then
        renumbered=$((renumbered+1)); echo "renumbered: $f: $found"
      else differ=$((differ+1)); echo "differs: $f: $found"; fi ;;
    *.ilean|*.c)
      if [ ! -e "$a" ]; then missing=$((missing+1)); echo "not in $2: $f"
      elif cmp -s "$a" "$b"; then files=$((files+1))
      else differ=$((differ+1)); echo "differs: $f"; fi ;;
    *) ;;
  esac
done < <(cd "$1" && find . -type f | sed 's|^\./||' | sort)
echo "modules: $bytes byte for byte, $values the same in values, $renumbered the same but for numbers in names; $files other files the same; $differ differ, $missing not in $2"
[ $differ = 0 ]
