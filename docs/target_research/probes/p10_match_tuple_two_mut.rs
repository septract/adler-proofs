// Probe: match on a tuple of two &mut. The list-pair test in loops-rec.rs
// already does this, but let's confirm in isolation.

pub fn swap_if_unequal(a: &mut u32, b: &mut u32) {
    match (a, b) {
        (x, y) if *x != *y => {
            let t = *x;
            *x = *y;
            *y = t;
        }
        _ => {}
    }
}
