/-!
# Addresses as keys of hash tables

On the machine, as with Lean's runtime, the address of an object is a multiple of 8, and so are
the places of objects in files. `Std.HashMap` takes the place in its table from the low bits of a
hash, folded with a few higher ones, and the hash of a `USize` is the number itself: the objects
made one after the other then go to an eighth of the places, and each lookup goes through a list
about eight times as long. Our own tables of addresses use this key instead, the same mixing as
`Core.addressKey`: a different number for each address, with mixed low bits.
-/

namespace LeanMachine

@[inline] unsafe def addrKey {α : Type} (a : @& α) : USize :=
  let k := (ptrAddrUnsafe a).toUInt64 * 0x9E3779B97F4A7C15
  (k ^^^ (k >>> 32)).toUSize

end LeanMachine
