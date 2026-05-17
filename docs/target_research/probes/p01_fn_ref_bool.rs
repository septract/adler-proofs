// Probe: generic fn taking Fn(&T) -> bool
// Hickory's Restrict::verify_unwrap had this shape and Aeneas died with
// "Internal error, please file an issue".

pub fn verify<T, F: Fn(&T) -> bool>(x: T, f: F) -> Result<T, T> {
    if f(&x) { Ok(x) } else { Err(x) }
}

pub fn use_verify(n: u32) -> Result<u32, u32> {
    verify(n, |v| *v < 100)
}
