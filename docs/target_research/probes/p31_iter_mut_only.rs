// Probe: just iter_mut, no zip. To isolate the iter_mut piece.

pub fn rem_array(s: &mut [u32; 4], m: u32) {
    for s_elt in s.iter_mut() {
        *s_elt %= m;
    }
}
