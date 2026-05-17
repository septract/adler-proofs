// Probe: the exact pattern U32X4::add_assign uses.
// `self.0.iter_mut().zip(other.0.iter())` + tuple-destructure + write through &mut.

pub fn add_arrays(s: &mut [u32; 4], o: &[u32; 4]) {
    for (s_elt, o_elt) in s.iter_mut().zip(o.iter()) {
        *s_elt += *o_elt;
    }
}
