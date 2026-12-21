"""Do two compiled modules hold the same values? Given two paths that end in `.olean`, compares
each file that Lean writes with them, byte for byte or else by value: objects with the same
contents count as the same, wherever they are and however often they are written. Prints what it
found, and fails if the values differ."""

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
    sys.exit(main(*sys.argv[1:3]))
