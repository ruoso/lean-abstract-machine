"""Writes damaged copies of a compiled Lean file: corrupt.py FILE.olean DIR makes DIR/KIND for each
kind of damage. Those whose names start with `start-` are found when the file is opened."""

import struct
import sys

good = open(sys.argv[1], "rb").read()


def word(at):
    return struct.unpack_from("<Q", good, at)[0]


def write(name, at, value, n=8):
    b = bytearray(good)
    b[at:at + n] = value.to_bytes(n, "little")
    open(f"{sys.argv[2]}/{name}", "wb").write(b)


base, stop = word(80), word(88) + 96
objects = []
p = 104
while p < stop:
    header = word(p)
    tag, fields = header >> 56, header >> 48 & 0xff
    if tag <= 243:
        length = header >> 32 & 0xffff
    else:
        n = word(p + 8)
        digits = abs(struct.unpack("<i", struct.pack("<I", n >> 32))[0])
        length = {246: 24 + 8 * n, 248: 24 + n, 249: 32 + n, 250: 24 + 8 * digits}[tag]
    objects.append((p, tag, fields))
    p += (length + 7) // 8 * 8

root, last = word(96) - base, objects[-1][0]
first = next(p for p, tag, fields in objects if tag <= 243 and fields)
string = next(p for p, tag, _ in objects if tag == 249)
write("start-magic", 0, 0, 1)
write("start-version", 5, 99, 1)
write("start-length", 88, len(good))
write("start-root-outside", 96, base + stop + 800)
write("start-root-odd-place", 96, base + root + 4)
open(f"{sys.argv[2]}/start-half", "wb").write(good[:len(good) // 2])
write("root-kind", root + 7, 255, 1)
write("root-too-long", root + 4, 0xffff, 2)
write("root-in-itself", root + 8, base + root)
write("root-to-header", root + 8, base + 8)
write("forward", first + 8, base + last)
write("text", string + 32, 0xff, 1)
