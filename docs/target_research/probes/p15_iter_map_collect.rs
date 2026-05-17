// Probe: classic iter-map-collect chain.

pub fn double_all(s: &[u8]) -> Vec<u16> {
    s.iter().map(|x| (*x as u16) * 2).collect()
}
