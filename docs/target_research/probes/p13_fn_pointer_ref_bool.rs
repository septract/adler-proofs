// Probe: function pointer (not closure) taking &T -> bool.

pub fn verify<T>(x: T, f: fn(&T) -> bool) -> Result<T, T> {
    if f(&x) { Ok(x) } else { Err(x) }
}
