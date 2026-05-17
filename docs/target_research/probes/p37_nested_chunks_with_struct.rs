// Probe: nested chunks_exact + struct constructed inside inner loop + two += ops.
// Combines all the elements of the algo::compute inner loop.

use std::ops::AddAssign;

#[derive(Copy, Clone)]
pub struct V4(pub [u32; 4]);

impl V4 {
    fn from(bytes: &[u8]) -> Self {
        V4([
            u32::from(bytes[0]),
            u32::from(bytes[1]),
            u32::from(bytes[2]),
            u32::from(bytes[3]),
        ])
    }
}

impl AddAssign<V4> for V4 {
    fn add_assign(&mut self, other: V4) {
        for i in 0..4 {
            self.0[i] += other.0[i];
        }
    }
}

pub fn process(bytes: &[u8]) -> (V4, V4) {
    let mut a = V4([0; 4]);
    let mut b = V4([0; 4]);
    for chunk in bytes.chunks_exact(16) {
        for byte_vec in chunk.chunks_exact(4) {
            let val = V4::from(byte_vec);
            a += val;
            b += a;
        }
    }
    (a, b)
}
