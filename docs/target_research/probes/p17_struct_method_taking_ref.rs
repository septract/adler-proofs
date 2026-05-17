// Probe: struct method taking `&self`, returning bool computed via comparison.

pub struct Range {
    pub lo: u32,
    pub hi: u32,
}

impl Range {
    pub fn contains(&self, x: u32) -> bool {
        self.lo <= x && x < self.hi
    }
}
