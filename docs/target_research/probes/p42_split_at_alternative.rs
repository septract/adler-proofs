// Semantically identical to p41 but using split_at instead of remainder().
// If this works, it's the path to fix algo::compute.

pub fn min_repro_split_at(bytes: &[u8]) -> usize {
    let chunk_end = bytes.len() - bytes.len() % 4;
    let (chunk_bytes, rem) = bytes.split_at(chunk_end);
    let rem_len = rem.len();
    for _ in chunk_bytes.chunks_exact(4) {}
    rem_len
}
