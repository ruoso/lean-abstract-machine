//! Objects of files that are trusted (`trust_files`): in a test program of its own, as this holds
//! for the rest of the program.

use lean_machine_obj::*;
use std::alloc::Layout;

type W = Word<u64>;

fn put(b: &mut [u8], at: usize, words: &[u64]) {
    for (i, w) in words.iter().enumerate() {
        b[at + 8 * i..at + 8 * i + 8].copy_from_slice(&w.to_le_bytes());
    }
}

#[test]
fn trusted_fields_are_read_as_they_are() {
    let l = Layout::from_size_align(256, Span::ALIGN).unwrap();
    // SAFETY: the layout is not empty, and the memory is zeroed, kept and given out once.
    let b = unsafe {
        let p = std::alloc::alloc_zeroed(l);
        assert!(!p.is_null());
        std::slice::from_raw_parts_mut(p, 256)
    };
    let base = b.as_ptr() as u64;
    let head = |size: u64, other: u64, kind: u64| kind << 56 | other << 48 | size << 32;
    // A string; a large number of one digit; a constructor that refers to both, and to a number.
    put(b, 0, &[head(0, 0, 249), 3, 3, 2]);
    b[32..35].copy_from_slice(b"hi\0");
    put(b, 40, &[head(0, 0, 250), 1 << 32 | 1, 0, 1 << 63]);
    put(b, 72, &[head(32, 3, 1), base, base + 40, 7 << 1 | 1]);
    let span = Span::new(b).unwrap();
    // SAFETY: these are as Lean writes them.
    unsafe { trust_files() };
    let Some(Reach::Word(r)) = span.reach::<W>(base + 72, 256) else { panic!() };
    let c = r.as_ctor().unwrap();
    let Some(Field::Word(s)) = c.field(0) else { panic!() };
    let Is::File(s) = s.is() else { panic!() };
    assert_eq!((s.kind(), s.bytes()), (FileKind::Str, &b"hi"[..]));
    // A large number is still a value of its own.
    assert!(matches!(c.field(1), Some(Field::Big(d)) if d.len() == 32));
    assert!(matches!(c.field(2), Some(Field::Word(n)) if matches!(n.is(), Is::Nat(7))));
    // The root is still checked.
    assert!(span.reach::<W>(base + 72, 80).is_none());
}
