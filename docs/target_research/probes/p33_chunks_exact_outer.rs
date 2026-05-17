// Probe: chunks_exact with `.remainder()` usage. Used by compute.

pub fn count_chunks(bytes: &[u8]) -> usize {
    let chunk_iter = bytes.chunks_exact(16);
    let rem_len = chunk_iter.remainder().len();
    let mut n: usize = 0;
    for _ in chunk_iter {
        n += 1;
    }
    n + rem_len
}
