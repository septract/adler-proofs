// Probe: concrete (not generic) closure taking &T -> bool.
// Does the failure key on the closure-takes-ref shape, or only when generic?

pub fn verify_u32(x: u32, f: impl Fn(&u32) -> bool) -> Result<u32, u32> {
    if f(&x) { Ok(x) } else { Err(x) }
}
