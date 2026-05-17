// Probe: writing to a mutable slice via index.

pub fn zero_first_n(s: &mut [u8], n: usize) {
    let mut i = 0;
    while i < n && i < s.len() {
        s[i] = 0;
        i += 1;
    }
}
