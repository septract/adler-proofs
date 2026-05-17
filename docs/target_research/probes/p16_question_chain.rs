// Probe: chain of `?` operators on Result<T, E>.

pub fn chain(s: &[u8]) -> Result<u8, &'static str> {
    let a = s.first().ok_or("no first")?;
    let b = s.get(1).ok_or("no second")?;
    Ok(a.wrapping_add(*b))
}
