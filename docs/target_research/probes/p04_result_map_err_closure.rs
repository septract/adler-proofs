// Probe: Result::map_err with a closure.

pub fn relabel_err(r: Result<u32, &'static str>) -> Result<u32, u32> {
    r.map_err(|_| 42u32)
}
