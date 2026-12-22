"""Do two compiled modules hold the same values? Given two paths that end in `.olean`, compares
each file that Lean writes with them, byte for byte or else by value: objects with the same
contents count as the same, wherever they are and however often they are written. Prints what it
found, and fails if the values differ.

With `--renumbered`, names may also differ in their numbers, as long as each name of the first
module stands for one of the second throughout, and no two for the same one. Lean's runtime
decides some of what it shares by reference counts, which the machine does not have, and so in a
few modules it makes another number of fresh names on the way: see the README. Any other
difference is reported, with where it is."""

import os
import struct
import sys

PARTS = [".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir"]


def word(b, i):
    return struct.unpack_from("<Q", b, i)[0]


def load(path, canon, table):
    """The value of the file's root, as a number in `table`. Objects of earlier parts of the same
    module are in `canon`, by address, and so are this file's afterwards."""
    b = open(path, "rb").read()
    if b[:5] != b"olean":
        raise SystemExit(f"{path}: not a compiled Lean file")
    base, size = word(b, 80), word(b, 88)

    def ref(w):
        return ("word", w) if w & 1 else canon[w]

    p, stop = 104, 96 + size
    while p < stop:
        h = word(b, p)
        small, other, tag = (h >> 32) & 0xFFFF, (h >> 48) & 0xFF, h >> 56
        if tag <= 244:
            n = small
            fields = tuple(ref(word(b, p + 8 + 8 * i)) for i in range(other))
            key = ("ctor", tag, fields, b[p + 8 + 8 * other : p + n])
        elif tag == 246:
            k = word(b, p + 8)
            n = 24 + 8 * k
            key = ("array", tuple(ref(word(b, p + 24 + 8 * i)) for i in range(k)))
        elif tag in (248, 249):
            n = (24 if tag == 248 else 32) + word(b, p + 8)
            key = (tag, other, b[p + 8 : p + n])
        elif tag == 250:
            n = small
            # Not where the digits are, which differs from copy to copy.
            key = ("mpz", word(b, p + 8), b[p + 24 : p + n])
        else:
            raise SystemExit(f"{path}: an object of kind {tag} at {p}")
        canon[base + p] = table.setdefault(key, len(table))
        p += (n + 7) // 8 * 8
    return ref(word(b, 96))


def parse(path):
    """The objects of a file, by address, and its root."""
    b = open(path, "rb").read()
    if b[:5] != b"olean":
        raise SystemExit(f"{path}: not a compiled Lean file")
    base, size = word(b, 80), word(b, 88)
    objs = {}
    p, stop = 104, 96 + size
    while p < stop:
        h = word(b, p)
        small, other, tag = (h >> 32) & 0xFFFF, (h >> 48) & 0xFF, h >> 56
        if tag <= 244:
            n = small
            o = ("ctor", tag, tuple(word(b, p + 8 + 8 * i) for i in range(other)), b[p + 8 + 8 * other : p + n])
        elif tag == 246:
            k = word(b, p + 8)
            n = 24 + 8 * k
            o = ("array", 0, tuple(word(b, p + 24 + 8 * i) for i in range(k)), b"")
        elif tag in (248, 249):
            n = (24 if tag == 248 else 32) + word(b, p + 8)
            o = ("bytes", tag, (), bytes([other]) + b[p + 8 : p + n])
        elif tag == 250:
            n = small
            o = ("mpz", 0, (), word(b, p + 8).to_bytes(8, "little") + b[p + 24 : p + n])
        else:
            raise SystemExit(f"{path}: an object of kind {tag} at {p}")
        objs[base + p] = o
        p += (n + 7) // 8 * 8
    return objs, word(b, 96)


class Names:
    """Which words of one side are names: `Name.str` and `Name.num` are constructors 1 and 2, with a
    prefix, a string or a number, and a hash."""

    def __init__(self, objs):
        self.objs, self.known = objs, {1: ()}

    def of(self, w):
        """The name as a tuple of strings and numbers, or None if it is not one. The anonymous name
        is the scalar 0, as are other values: it counts only as the prefix of another name."""
        if w & 1:
            return None
        return self.prefix(w)

    def prefix(self, w):
        if w in self.known:
            return self.known[w]
        o = self.objs.get(w)
        r = None
        if not w & 1 and o and o[0] == "ctor" and o[1] in (1, 2) and len(o[2]) == 2 and len(o[3]) == 8:
            pre, x = o[2]
            pre = self.prefix(pre)
            if pre is not None:
                if o[1] == 1:
                    t = self.objs.get(x)
                    if t and t[0] == "bytes" and t[1] == 249:
                        r = pre + (t[3][25:-1].decode("utf8", "replace"),)
                elif x & 1:
                    r = pre + (x >> 1,)
                elif self.objs.get(x, ("",))[0] == "mpz":
                    r = pre + (("mpz", self.objs[x][3]),)
        self.known[w] = r
        return r


def shape(n):
    return tuple(c if isinstance(c, str) else 0 for c in n)


def show(n):
    return ".".join(str(c) if not isinstance(c, tuple) else "<big>" for c in n) or "[anonymous]"


class Renumbered:
    """Both sides of a module, compared part by part, with one renumbering of names for all."""

    def __init__(self):
        self.objs, self.names = ({}, {}), None
        self.there, self.back, self.done = {}, {}, set()

    def add(self, i, path):
        objs, root = parse(path)
        self.objs[i].update(objs)
        return root

    def compare(self, x, y):
        """None if the values are the same up to renumbering, or else what differs and where."""
        if self.names is None:
            self.names = (Names(self.objs[0]), Names(self.objs[1]))
        stack = [(x, y, ())]
        while stack:
            a, b, path = stack.pop()
            if (a, b) in self.done:
                continue
            self.done.add((a, b))
            na, nb = self.names[0].of(a), self.names[1].of(b)
            if na is not None or nb is not None:
                if na is None or nb is None or shape(na) != shape(nb):
                    return f"{path}: " + " and ".join("not a name" if n is None else show(n) for n in (na, nb))
                if self.there.setdefault(na, nb) != nb or self.back.setdefault(nb, na) != na:
                    return f"{path}: {show(na)} would be both {show(self.there[na])} and {show(nb)}" \
                        if self.there[na] != nb else f"{path}: {show(self.back[nb])} and {show(na)} would both be {show(nb)}"
                continue
            if a & 1 or b & 1:
                if a != b:
                    return f"{path}: {a >> 1 if a & 1 else 'an object'} and {b >> 1 if b & 1 else 'an object'}"
                continue
            oa, ob = self.objs[0].get(a), self.objs[1].get(b)
            if oa is None or ob is None:
                return f"{path}: outside the files"
            if oa[:2] != ob[:2] or len(oa[2]) != len(ob[2]) or oa[3] != ob[3]:
                return f"{path}: {oa[0]} {oa[1]} with {len(oa[2])} fields and {ob[0]} {ob[1]} with {len(ob[2])}"
            for i, (c, d) in enumerate(zip(oa[2], ob[2])):
                stack.append((c, d, path + (i,)))
        return None

    def renamed(self):
        return [(a, b) for a, b in self.there.items() if a != b]


def renumbered(a, b):
    stems = [x[: -len(".olean")] for x in (a, b)]
    r = Renumbered()
    found = []
    for part in PARTS:
        paths = [s + part for s in stems]
        here = [os.path.exists(p) for p in paths]
        if not any(here):
            continue
        if not all(here):
            print(f"{part}: only one of them")
            return 1
        x, y = (open(p, "rb").read() for p in paths)
        rx, ry = r.add(0, paths[0]), r.add(1, paths[1])
        if x == y:
            found.append("same bytes")
            continue
        r.names = None
        why = r.compare(rx, ry)
        if why:
            print(f"{part}: other values at {why}")
            return 1
        found.append(f"same values, {len(y) - len(x):+} bytes")
    same = found.count("same bytes")
    others = [f for f in found if f != "same bytes"]
    moved = r.renamed()
    print(f"{len(found)} files, {same} of them byte for byte" + "".join(f"; {f}" for f in others)
          + (f"; {len(moved)} {'name' if len(moved) == 1 else 'names'} renumbered, as {show(moved[0][0])} to {show(moved[0][1])}"
             if moved else ""))
    return 0


def main(a, b):
    stems = [x[: -len(".olean")] for x in (a, b)]
    table = {}
    canons = ({}, {})
    found = []
    for part in PARTS:
        paths = [s + part for s in stems]
        here = []
        for p in paths:
            try:
                open(p, "rb").close()
                here.append(True)
            except FileNotFoundError:
                here.append(False)
        if not any(here):
            continue
        if not all(here):
            print(f"{part}: only one of them")
            return 1
        x, y = (open(p, "rb").read() for p in paths)
        if x == y:
            found.append("same bytes")
        rx = load(paths[0], canons[0], table)
        ry = load(paths[1], canons[1], table)
        if x == y:
            continue
        if rx != ry:
            print(f"{part}: other values")
            return 1
        found.append(f"same values, {len(y) - len(x):+} bytes")
    same = found.count("same bytes")
    others = [f for f in found if f != "same bytes"]
    print(f"{len(found)} files, {same} of them byte for byte" + "".join(f"; {f}" for f in others))
    return 0


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--renumbered"]
    sys.exit((renumbered if "--renumbered" in sys.argv else main)(*args[:2]))
