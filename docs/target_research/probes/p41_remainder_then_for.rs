// Probe: remainder() called on chunks_exact iter BEFORE for-loop consumes it.

pub fn min_repro(bytes: &[u8]) -> usize {
    let chunk_iter = bytes.chunks_exact(4);
    let rem = chunk_iter.remainder();
    let rem_len = rem.len();
    for _ in chunk_iter {}
    rem_len
}
