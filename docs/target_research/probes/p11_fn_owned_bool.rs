// Probe: variant of p01 — closure takes T by value, not &T.
// Does the failure key on the &T arg, or on Fn-with-any-arg-bound?

pub fn verify<T, F: Fn(T) -> bool>(x: T, f: F) -> Result<T, T>
where T: Copy
{
    if f(x) { Ok(x) } else { Err(x) }
}
