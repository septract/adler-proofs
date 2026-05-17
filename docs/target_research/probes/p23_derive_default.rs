// Probe: small struct with `#[derive(Default, Clone, Copy)]` and methods.

#[derive(Default, Clone, Copy)]
pub struct Pair {
    pub a: u16,
    pub b: u16,
}

impl Pair {
    pub fn combine(self) -> u32 {
        (self.a as u32) << 16 | (self.b as u32)
    }

    pub fn split(combined: u32) -> Pair {
        Pair {
            a: (combined >> 16) as u16,
            b: combined as u16,
        }
    }
}
