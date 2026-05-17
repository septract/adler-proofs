// Probe: slice.iter().any(predicate).

pub fn has_zero(s: &[u8]) -> bool {
    s.iter().any(|x| *x == 0)
}
