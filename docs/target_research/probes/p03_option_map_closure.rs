// Probe: Option::map with a closure.

pub fn double_if_some(x: Option<u32>) -> Option<u32> {
    x.map(|v| v * 2)
}
