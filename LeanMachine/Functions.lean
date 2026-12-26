import LeanMachine.Prim

/-!
# The table of a program's functions by name

The interpreter of Lean's code (`Eval.lean`) calls the program's own functions where it can, instead of
interpreting their code: it looks them up by name with the operation `findFunction`. The table it
searches is part of the program, and in a compiled program part of its binary: bytes that are read
where they are, without making anything of them first (`rust/src/functions.rs` reads the same).

All numbers are little-endian. First the number of entries (4 bytes), then the entries in the order
of the hashes of their names, 24 bytes each: the hash (8), where the name is among the names (4), the
module (4), the number of arguments (4) and the function (4). Then the names, each as its number of
components (4) and the components from the last one: `1`, the length (4) and the bytes of a string,
or `2` and a number (8). A name is found only if its module is in the set given with it, as bits.
-/

namespace LeanMachine.Functions

open Lean

def put32 (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 4).foldl (fun b i => b.push (n >>> (8 * i)).toUInt8) b

def put64 (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (n >>> (8 * i)).toUInt8) b

def get32 (b : ByteArray) (p : Nat) : Nat :=
  (List.range 4).foldl (fun n i => n + ((b.get! (p + i)).toNat <<< (8 * i))) 0

def get64 (b : ByteArray) (p : Nat) : Nat :=
  (List.range 8).foldl (fun n i => n + ((b.get! (p + i)).toNat <<< (8 * i))) 0

/-- A name's components, from the last one. -/
def components : Name → Array (String ⊕ Nat)
  | .anonymous => #[]
  | .str p s => #[.inl s] ++ components p
  | .num p i => #[.inr i] ++ components p

def putName (b : ByteArray) (n : Name) : ByteArray :=
  let cs := components n
  cs.foldl (init := put32 b cs.size) fun b c => match c with
    | .inl s => let s := s.toUTF8; put32 (b.push 1) s.size ++ s
    | .inr i => put64 (b.push 2) i

/-- The table of functions given as their name, module, number of arguments and number. Names with
numbers of 2^64 or more, which no function has, are left out. -/
def encode (entries : Array (Name × Nat × Nat × Nat)) : ByteArray := Id.run do
  let entries := entries.filter fun (n, _) => (components n).all fun | .inr i => i < 2 ^ 64 | _ => true
  let sorted := entries.qsort fun a b => a.1.hash < b.1.hash
  let mut names := ByteArray.empty
  let mut records := put32 .empty sorted.size
  for (n, m, arity, f) in sorted do
    records := put32 (put32 (put32 (put32 (put64 records n.hash.toNat) names.size) m) arity) f
    names := putName names n
  return records ++ names

/-- The set of modules with these numbers, as bits. -/
def modules (ms : Array Nat) : ByteArray :=
  let size := ms.foldl (fun s m => max s (m / 8 + 1)) 0
  ms.foldl (init := ⟨.replicate size 0⟩) fun b m => b.set! (m / 8) (b.get! (m / 8) ||| (1 <<< (m % 8)).toUInt8)

def has (set : ByteArray) (m : Nat) : Bool :=
  m / 8 < set.size && (set.get! (m / 8) >>> (m % 8).toUInt8) &&& 1 == 1

open Core in
/-- The hash of a name, which Lean keeps in it. -/
def nameHash? : Val → Option Nat
  | .nat 0 | .ctor 0 #[] _ _ => some 1723
  | .ctor 1 _ s _ | .ctor 2 _ s _ => if s.size ≥ 8 then some (get64 s 0) else none
  | _ => none

open Core in
/-- Whether the name at `p`, with `k` components left, is `v`. -/
partial def sameName (b : ByteArray) (p k : Nat) (v : Val) : Bool :=
  if k == 0 then v matches .nat 0 | .ctor 0 #[] _ _ else
  match v with
  | .ctor 1 #[q, .str s] _ _ =>
    let n := get32 b (p + 1)
    b.get! p == 1 && (b.extract (p + 5) (p + 5 + n)).data == s.toUTF8.data && sameName b (p + 5 + n) (k - 1) q
  | .ctor 2 #[q, .nat i] _ _ => b.get! p == 2 && get64 b (p + 1) == i && sameName b (p + 9) (k - 1) q
  | _ => false

open Core in
/-- The number of arguments and the function of the name `v`, if one of the modules in `set` has it. -/
def find (table set : ByteArray) (v : Val) : Option (Nat × Nat) := Id.run do
  let some h := nameHash? v | return none
  if table.size < 4 then return none
  let count := get32 table 0
  let hash (i : Nat) := get64 table (4 + 24 * i)
  -- The first entry with this hash or a larger one.
  let mut (lo, hi) := (0, count)
  while lo < hi do
    let mid := (lo + hi) / 2
    if hash mid < h then lo := mid + 1 else hi := mid
  let names := 4 + 24 * count
  let mut i := lo
  while i < count && hash i == h do
    let r := 4 + 24 * i
    if has set (get32 table (r + 12)) then
      let p := names + get32 table (r + 8)
      if sameName table (p + 4) (get32 table p) v then
        return some (get32 table (r + 16), get32 table (r + 20))
    i := i + 1
  return none

end LeanMachine.Functions
