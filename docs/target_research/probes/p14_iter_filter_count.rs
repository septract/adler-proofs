// Probe: iterator combinator chain with closure filter.

pub fn count_zero(s: &[u8]) -> usize {
    s.iter().filter(|x| **x == 0).count()
}
