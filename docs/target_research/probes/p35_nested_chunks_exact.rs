// Probe: nested chunks_exact loops.

pub fn count_bytes(bytes: &[u8]) -> usize {
    let mut n: usize = 0;
    for chunk in bytes.chunks_exact(16) {
        for _ in chunk.chunks_exact(4) {
            n += 1;
        }
    }
    n
}
