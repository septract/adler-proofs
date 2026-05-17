// Probe: `for &byte in slice.iter()` — the form crc32fast::baseline uses.

pub fn xor_all(buf: &[u8]) -> u8 {
    let mut acc: u8 = 0;
    for &byte in buf.iter() {
        acc ^= byte;
    }
    acc
}
