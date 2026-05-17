// Probe: wrapping_mul on u64 in a loop, FNV-shaped.

const PRIME: u64 = 0x100000001b3;
const INITIAL: u64 = 0xcbf29ce484222325;

pub fn fnv_like(bytes: &[u8]) -> u64 {
    let mut h = INITIAL;
    let mut i = 0;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(PRIME);
        i += 1;
    }
    h
}
