"""Writes changed copies of a compiled Lean file, to try `oleans.py --renumbered` on: renumber.py
FILE.olean DIR makes DIR/KIND/ with the file under its own name, and its other parts, for each KIND:
- `renumbered`, where one name has another number, which no name had: the same up to renumbering;
- `merged`, where one name has the number of another, so that two names became one: not the same;
- `literal`, where a number in a term is another: not the same."""

import os
import shutil
import struct
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(__file__))
import oleans  # noqa: E402

path, out = sys.argv[1:3]
good = open(path, "rb").read()
objs, _ = oleans.parse(path)
base = struct.unpack_from("<Q", good, 80)[0]
names = oleans.Names(objs)


def write(kind, at, value):
    b = bytearray(good)
    b[at - base : at - base + 8] = value.to_bytes(8, "little")
    os.makedirs(f"{out}/{kind}", exist_ok=True)
    open(f"{out}/{kind}/{os.path.basename(path)}", "wb").write(b)
    stem = path[: -len(".olean")]
    for part in oleans.PARTS[1:]:
        if os.path.exists(stem + part):
            shutil.copyfile(stem + part, f"{out}/{kind}/{os.path.basename(stem)}{part}")


# Names that end in a number, which is a scalar in the object's second field, and that are not
# only the prefix of others: two names that become one must stay so in what refers to them.
prefixes = {objs[a][2][0] for a in objs if names.of(a)}
numbered = [(a, n) for a in objs if (n := names.of(a)) and isinstance(n[-1], int) and objs[a][2][1] & 1
            and a not in prefixes]
taken = {n for a in objs if (n := names.of(a))}
siblings = {}
for a, n in numbered:
    siblings.setdefault(n[:-1], []).append((a, n))
a, b = next(s for s in siblings.values() if len(s) > 1)[:2]
fresh = max(n[-1] for _, n in numbered) + 1000
assert a[1][:-1] + (fresh,) not in taken
write("renumbered", a[0] + 16, 2 * fresh + 1)
write("merged", a[0] + 16, 2 * b[1][-1] + 1)
# A term `.lit (.natVal n)`: constructor 9, whose field is constructor 0 with a scalar.
lit = next(f for o in objs.values() if o[0] == "ctor" and o[1] == 9 and not (f := o[2][0]) & 1
           and objs[f][1] == 0 and objs[f][2][0] & 1)
write("literal", lit + 8, objs[lit][2][0] + 2)
