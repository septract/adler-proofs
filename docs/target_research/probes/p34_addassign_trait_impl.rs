// Probe: implementing `AddAssign` trait on a wrapper struct.

use std::ops::AddAssign;

#[derive(Copy, Clone)]
pub struct V4(pub [u32; 4]);

impl AddAssign<V4> for V4 {
    fn add_assign(&mut self, other: V4) {
        let mut i = 0;
        while i < 4 {
            self.0[i] += other.0[i];
            i += 1;
        }
    }
}

pub fn test_use(mut x: V4, y: V4) -> V4 {
    x += y;
    x
}
