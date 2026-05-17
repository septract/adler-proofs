// Probe: same effect as p30 but using indexed access (which works in p06).
// If p30 fails and this works, we know zip+iter_mut is the issue.

pub fn add_arrays_indexed(s: &mut [u32; 4], o: &[u32; 4]) {
    let mut i = 0;
    while i < 4 {
        s[i] += o[i];
        i += 1;
    }
}
