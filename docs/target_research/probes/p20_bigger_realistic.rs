// Probe: a more realistic small function — bytewise comparison, returns Ordering-style i8.
// Pattern: loop with two slices and early returns. Real code shape (memcmp-like).

pub fn compare_bytes(a: &[u8], b: &[u8]) -> i8 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    while i < n {
        if a[i] < b[i] { return -1; }
        if a[i] > b[i] { return 1; }
        i += 1;
    }
    if a.len() < b.len() { -1 }
    else if a.len() > b.len() { 1 }
    else { 0 }
}
