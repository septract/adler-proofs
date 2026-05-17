// Probe: for (i, x) in slice.iter().enumerate().

pub fn first_zero(s: &[u8]) -> Option<usize> {
    for (i, x) in s.iter().enumerate() {
        if *x == 0 {
            return Some(i);
        }
    }
    None
}
