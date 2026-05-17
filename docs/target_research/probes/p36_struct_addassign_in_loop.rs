// Probe: two += operations on the same struct inside a loop (interleaved updates).

use std::ops::AddAssign;

#[derive(Copy, Clone)]
pub struct V4(pub [u32; 4]);

impl AddAssign<V4> for V4 {
    fn add_assign(&mut self, other: V4) {
        for i in 0..4 {
            self.0[i] += other.0[i];
        }
    }
}

pub fn double_accumulate(xs: &[V4]) -> (V4, V4) {
    let mut a = V4([0; 4]);
    let mut b = V4([0; 4]);
    for chunk in xs.chunks_exact(1) {
        let v = chunk[0];
        a += v;
        b += a;
    }
    (a, b)
}
