// Same as p38 but no mutation of a/b after the inner loop.

use std::ops::AddAssign;

#[derive(Copy, Clone)]
pub struct V4(pub [u32; 4]);

impl V4 {
    fn from(bytes: &[u8]) -> Self {
        V4([u32::from(bytes[0]), u32::from(bytes[1]),
            u32::from(bytes[2]), u32::from(bytes[3])])
    }
}

impl AddAssign<V4> for V4 {
    fn add_assign(&mut self, other: V4) {
        for i in 0..4 { self.0[i] += other.0[i]; }
    }
}

pub fn process(bytes: &[u8]) -> (u32, u32, V4, V4) {
    const CHUNK_SIZE: usize = 16;
    let a: u32 = 1;
    let b: u32 = 0;
    let mut a_vec = V4([0; 4]);
    let mut b_vec = a_vec;

    let chunk_iter = bytes.chunks_exact(CHUNK_SIZE);
    let remainder_chunk = chunk_iter.remainder();
    for chunk in chunk_iter {
        for byte_vec in chunk.chunks_exact(4) {
            let val = V4::from(byte_vec);
            a_vec += val;
            b_vec += a_vec;
        }
    }
    let _ = remainder_chunk;
    (a, b, a_vec, b_vec)
}
