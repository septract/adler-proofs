// Probe: early return from a `for` loop (works in `while` per loops-rec.rs).

pub fn first_nonzero(s: &[u8]) -> u8 {
    for x in s {
        if *x != 0 {
            return *x;
        }
    }
    0
}
