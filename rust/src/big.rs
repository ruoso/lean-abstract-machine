//! Natural numbers of any size: 64-bit digits, lowest first, without zeros at the top.

use std::cmp::Ordering;

pub type Big = Vec<u64>;

pub fn norm(mut a: Big) -> Big {
    while a.last() == Some(&0) {
        a.pop();
    }
    a
}

pub fn cmp(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

pub fn add(a: &[u64], b: &[u64]) -> Big {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = Vec::with_capacity(a.len() + 1);
    let mut carry = false;
    for (i, &x) in a.iter().enumerate() {
        let (s, c1) = x.overflowing_add(b.get(i).copied().unwrap_or(0));
        let (s, c2) = s.overflowing_add(carry as u64);
        out.push(s);
        carry = c1 | c2;
    }
    if carry {
        out.push(1);
    }
    out
}

/// `a - b`, where `a ≥ b`.
pub fn sub(a: &[u64], b: &[u64]) -> Big {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = false;
    for (i, &x) in a.iter().enumerate() {
        let (s, c1) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        let (s, c2) = s.overflowing_sub(borrow as u64);
        out.push(s);
        borrow = c1 | c2;
    }
    debug_assert!(!borrow);
    norm(out)
}

pub fn mul(a: &[u64], b: &[u64]) -> Big {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let t = x as u128 * y as u128 + out[i + j] as u128 + carry;
            out[i + j] = t as u64;
            carry = t >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    norm(out)
}

pub fn shl(a: &[u64], n: usize) -> Big {
    if a.is_empty() {
        return vec![];
    }
    let (words, bits) = (n / 64, n % 64);
    let mut out = vec![0; words];
    if bits == 0 {
        out.extend_from_slice(a);
        return out;
    }
    let mut carry = 0;
    for &x in a {
        out.push(x << bits | carry);
        carry = x >> (64 - bits);
    }
    out.push(carry);
    norm(out)
}

pub fn shr(a: &[u64], n: usize) -> Big {
    let (words, bits) = (n / 64, n % 64);
    if words >= a.len() {
        return vec![];
    }
    let a = &a[words..];
    if bits == 0 {
        return a.to_vec();
    }
    let out = (0..a.len()).map(|i| a[i] >> bits | a.get(i + 1).map_or(0, |x| x << (64 - bits)));
    norm(out.collect())
}

/// Quotient and remainder, for `b ≠ 0`.
pub fn divrem(a: &[u64], b: &[u64]) -> (Big, Big) {
    if cmp(a, b) == Ordering::Less {
        return (vec![], a.to_vec());
    }
    if b.len() == 1 {
        let d = b[0] as u128;
        let mut q = vec![0; a.len()];
        let mut r = 0u128;
        for i in (0..a.len()).rev() {
            let t = r << 64 | a[i] as u128;
            q[i] = (t / d) as u64;
            r = t % d;
        }
        return (norm(q), norm(vec![r as u64]));
    }
    // Knuth's algorithm D, after shifting so that the top digit of `b` is at least half the base.
    let s = b[b.len() - 1].leading_zeros() as usize;
    let b = shl(b, s);
    let mut a = shl(a, s);
    a.push(0);
    let n = b.len();
    if a.len() < n + 1 {
        a.resize(n + 1, 0);
    }
    let m = a.len() - n - 1;
    let (b1, b2) = (b[n - 1] as u128, b[n - 2] as u128);
    let mut q = vec![0; m + 1];
    for j in (0..=m).rev() {
        let top = (a[j + n] as u128) << 64 | a[j + n - 1] as u128;
        let (mut qh, mut rh) = (top / b1, top % b1);
        while qh >> 64 != 0 || qh * b2 > (rh << 64 | a[j + n - 2] as u128) {
            qh -= 1;
            rh += b1;
            if rh >> 64 != 0 {
                break;
            }
        }
        let (mut carry, mut borrow) = (0u128, false);
        for i in 0..n {
            let p = qh * b[i] as u128 + carry;
            carry = p >> 64;
            let (x, c1) = a[i + j].overflowing_sub(p as u64);
            let (x, c2) = x.overflowing_sub(borrow as u64);
            a[i + j] = x;
            borrow = c1 | c2;
        }
        let (x, c1) = a[j + n].overflowing_sub(carry as u64);
        let (x, c2) = x.overflowing_sub(borrow as u64);
        a[j + n] = x;
        if c1 | c2 {
            qh -= 1;
            let mut carry = false;
            for i in 0..n {
                let (x, c1) = a[i + j].overflowing_add(b[i]);
                let (x, c2) = x.overflowing_add(carry as u64);
                a[i + j] = x;
                carry = c1 | c2;
            }
            a[j + n] = a[j + n].wrapping_add(carry as u64);
        }
        q[j] = qh as u64;
    }
    a.truncate(n);
    (norm(q), shr(&norm(a), s))
}

pub fn pow(a: &[u64], mut n: u64) -> Big {
    let mut base = a.to_vec();
    let mut out = vec![1];
    while n > 0 {
        if n & 1 == 1 {
            out = mul(&out, &base);
        }
        n >>= 1;
        if n > 0 {
            base = mul(&base, &base);
        }
    }
    out
}

/// `a ^ n % m`, and `a ^ n` if `m` is 0.
pub fn pow_mod(a: &[u64], n: &[u64], m: &[u64]) -> Big {
    let red = |x: Big| if m.is_empty() { x } else { divrem(&x, m).1 };
    let mut out = red(vec![1]);
    for i in (0..bits(n)).rev() {
        out = red(mul(&out, &out));
        if n[i / 64] >> (i % 64) & 1 == 1 {
            out = red(mul(&out, a));
        }
    }
    out
}

pub fn bits(a: &[u64]) -> usize {
    a.last().map_or(0, |x| a.len() * 64 - x.leading_zeros() as usize)
}

pub fn gcd(a: &[u64], b: &[u64]) -> Big {
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    while !b.is_empty() {
        let r = divrem(&a, &b).1;
        a = b;
        b = r;
    }
    a
}

pub fn bitwise(a: &[u64], b: &[u64], f: impl Fn(u64, u64) -> u64) -> Big {
    let at = |x: &[u64], i: usize| x.get(i).copied().unwrap_or(0);
    norm((0..a.len().max(b.len())).map(|i| f(at(a, i), at(b, i))).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers that come out the same in every run.
    struct Gen(u64);
    impl Gen {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        /// A number of up to `n` digits, often with digits that are all zeros or all ones.
        fn big(&mut self, n: usize) -> Big {
            let len = (self.next() % (n as u64 + 1)) as usize;
            norm((0..len).map(|_| match self.next() % 4 { 0 => 0, 1 => u64::MAX, _ => self.next() }).collect())
        }
    }

    fn of(x: u128) -> Big {
        norm(vec![x as u64, (x >> 64) as u64])
    }
    fn to(a: &[u64]) -> u128 {
        assert!(a.len() <= 2);
        a.iter().rev().fold(0u128, |x, d| x << 64 | *d as u128)
    }
    fn is_norm(a: &[u64]) -> bool {
        a.last() != Some(&0)
    }

    #[test]
    fn small_numbers_agree_with_u128() {
        let mut g = Gen(0x9e3779b97f4a7c15);
        for _ in 0..20000 {
            let (x, y) = (g.next() as u128, g.next() as u128 >> (g.next() % 64));
            let (a, b) = (of(x), of(y));
            assert_eq!(to(&add(&a, &b)), x + y);
            assert_eq!(to(&mul(&a, &b)), x * y);
            assert_eq!(cmp(&a, &b), x.cmp(&y));
            if x >= y {
                assert_eq!(to(&sub(&a, &b)), x - y);
            }
            let wide = x << 64 | g.next() as u128;
            if y > 0 {
                let (q, r) = divrem(&of(wide), &b);
                assert_eq!((to(&q), to(&r)), (wide / y, wide % y), "{wide} / {y}");
            }
            let n = (g.next() % 63) as usize;
            assert_eq!(to(&shl(&a, n)), x << n);
            assert_eq!(to(&shr(&of(wide), n)), wide >> n);
            assert_eq!(to(&bitwise(&a, &b, |p, q| p & q)), x & y);
            assert_eq!(to(&bitwise(&a, &b, |p, q| p ^ q)), x ^ y);
            assert_eq!(bits(&a), 128 - x.leading_zeros() as usize);
        }
    }

    #[test]
    fn large_numbers_satisfy_the_identities() {
        let mut g = Gen(12345);
        for _ in 0..2000 {
            let (a, b, c) = (g.big(9), g.big(9), g.big(4));
            let s = add(&a, &b);
            assert!(is_norm(&s));
            assert_eq!(sub(&s, &b), a);
            assert_eq!(mul(&a, &b), mul(&b, &a));
            assert_eq!(mul(&add(&a, &b), &c), add(&mul(&a, &c), &mul(&b, &c)));
            if !b.is_empty() {
                let (q, r) = divrem(&a, &b);
                assert!(is_norm(&q) && is_norm(&r));
                assert_eq!(cmp(&r, &b), Ordering::Less);
                assert_eq!(add(&mul(&q, &b), &r), a);
            }
            let n = (g.next() % 300) as usize;
            assert_eq!(shr(&shl(&a, n), n), a);
            assert_eq!(shl(&a, n), mul(&a, &pow(&[2], n as u64)));
            let g1 = gcd(&a, &b);
            if !g1.is_empty() {
                assert!(divrem(&a, &g1).1.is_empty() && divrem(&b, &g1).1.is_empty());
            }
        }
    }

    #[test]
    fn powers() {
        assert_eq!(pow(&[3], 0), vec![1]);
        assert_eq!(to(&pow(&[3], 80)), 3u128.pow(80));
        assert_eq!(pow(&[], 5), Vec::<u64>::new());
        let mut g = Gen(777);
        for _ in 0..200 {
            let (a, m) = (g.big(3), g.big(2));
            let n = g.next() % 50;
            let naive = if m.is_empty() { pow(&a, n) } else { divrem(&pow(&a, n), &m).1 };
            assert_eq!(pow_mod(&a, &of(n as u128), &m), naive);
        }
    }

    #[test]
    fn zero_has_no_digits() {
        assert_eq!(norm(vec![0, 0, 0]), Vec::<u64>::new());
        assert_eq!(sub(&[5], &[5]), Vec::<u64>::new());
        assert_eq!(mul(&[7, 7], &[]), Vec::<u64>::new());
        assert_eq!(bits(&[]), 0);
        assert_eq!(gcd(&[], &[12]), vec![12]);
    }
}
