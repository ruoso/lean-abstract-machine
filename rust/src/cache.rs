//! The machine's table of results for the whole run (`cacheFind`, `cacheAdd`).
//!
//! A key is a number and a name, which are compared as data. A program keeps there what it would
//! compute again otherwise, such as Lean's lookups of imported constants, which Lean's runtime
//! keeps in a table of its own (`const_cache.cpp`). Threads share the table. Two that add the same
//! key at the same time each add an entry: the first is found after that, and both are the
//! same result.

use crate::image::SpreadMap;
use crate::val::{Res, Trap, Val, B};
use std::sync::Mutex;

const SHARDS: usize = 64;

pub(crate) struct Table {
    shards: [Mutex<SpreadMap<u64, Vec<(u64, Val, Val)>>>; SHARDS],
}

impl Default for Table {
    fn default() -> Table {
        Table { shards: std::array::from_fn(|_| Mutex::default()) }
    }
}

/// The hash of a name: Lean's, kept in the name; 1723 for the anonymous one.
fn name_hash(n: B<'_>) -> Res<u64> {
    if n.as_enum() == Some(0) || n.as_nat() == Some(0) {
        return Ok(1723);
    }
    match n.as_ctor() {
        Some(c) if c.len() == 0 => Ok(1723),
        Some(c) => Ok(c.data().get(..8).map_or(0, |b| u64::from_le_bytes(b.try_into().unwrap_or_default()))),
        None => Err(Trap::notCtor),
    }
}

impl Table {
    fn place(k: u64, n: B<'_>) -> Res<(usize, u64)> {
        let h = name_hash(n)? ^ k.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        Ok(((h >> 58) as usize % SHARDS, h))
    }

    /// What was added for `k` and `n`, if anything.
    pub(crate) fn find(&self, k: u64, n: B<'_>) -> Res<Option<Val>> {
        let (s, h) = Self::place(k, n)?;
        let shard = lock(&self.shards[s]);
        if let Some(entries) = shard.get(&h) {
            for (k2, n2, v) in entries {
                if *k2 == k && crate::prim::name_eq(n2.b(), n)? {
                    return Ok(Some(v.clone()));
                }
            }
        }
        Ok(None)
    }

    pub(crate) fn add(&self, k: u64, n: Val, v: Val) -> Res<()> {
        let (s, h) = Self::place(k, n.b())?;
        lock(&self.shards[s]).entry(h).or_default().push((k, n, v));
        Ok(())
    }
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    // A panic ends the program, so no lock is ever left behind by one.
    m.lock().unwrap_or_else(|e| e.into_inner())
}
