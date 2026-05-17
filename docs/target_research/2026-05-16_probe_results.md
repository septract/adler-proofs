# Aeneas Probe Results

**Date:** 2026-05-16

20 probe files in `docs/target_research/probes/p*.rs`. Each is 5–15 LoC of
isolated Rust exhibiting one specific pattern. Charon + Aeneas were run on
each, log captured in `probes/out/<name>.aeneas.log`.

## Summary table

| # | Pattern | Result | Note |
|---|---------|--------|------|
| 01 | Generic fn `<T, F: Fn(&T) -> bool>(x: T, f: F)` | ✗ FAIL | "Internal error" |
| 02 | `Some(*buf.first()?)` | ✓ OK | Hickory's failure was something else |
| 03 | `Option::map(\|v\| v * 2)` | ✓ OK | Closure-by-value works |
| 04 | `Result::map_err(\|_\| 42)` | ✗ FAIL | "Pushed variables...do not have the same type" |
| 05 | `slice.iter().enumerate()` | ✓ OK | |
| 06 | `slice[i] = 0` (mutable index) | ✓ OK | |
| 07 | `slice.iter().any(\|x\| *x == 0)` | ✓ OK | |
| 08 | `Vec::push` in a loop | ✓ OK | |
| 09 | Early `return` from `for` loop | ✓ OK | |
| 10 | `match` on tuple of two `&mut` | ✓ OK | |
| 11 | `<T: Copy, F: Fn(T) -> bool>(x: T, f: F)` | ✓ OK | Owned-arg Fn closure works |
| 12 | `(x: u32, f: impl Fn(&u32) -> bool)` (concrete `&u32`) | ✗ FAIL | "Internal error" |
| 13 | `fn(&T) -> bool` (function pointer) | ✗ FAIL | "Arrow types with locally quantified regions" |
| 14 | `s.iter().filter(\|x\| **x == 0).count()` | ✗ FAIL | filter passes by ref → triggers Fn(&T) bug |
| 15 | `s.iter().map(\|x\| ...).collect()` | ✓ OK | map's signature here works |
| 16 | `s.first().ok_or(...)?` chained `?` | ✗ FAIL | "Internal error" — likely `?` on `Result<&T, ...>` |
| 17 | `&self` method `fn contains(&self, x: u32) -> bool` | ✓ OK | |
| 18 | Enum + `match` + loop applying ops | ✓ OK | |
| 19 | `for x in vec` over owned `Vec<u32>` | ✓ OK | |
| 20 | Memcmp-shaped slice loop | ✓ OK | **Real-shaped code** |

## The actual rule

**The single biggest blocker is closures/fn-pointers taking arguments by
reference.** Whether the closure is generic (`F: Fn(&T) -> bool`), concrete
(`impl Fn(&u32) -> bool`), or a function pointer (`fn(&T) -> bool`), the
result is always an internal error.

This is what killed `Restrict::verify_unwrap` in hickory and what kills
`.iter().filter(...)`.

But:
- `Fn() -> R` (no args): works
- `Fn(T) -> R` (owned arg): works
- `Fn(T1, T2) -> R` (multiple owned): not tested but very likely works
- `slice.iter().map(...)`: works (because map's closure receives the item)
- `slice.iter().any(predicate)`: works (where the predicate signature is
  `FnMut(&T) -> bool` — but we only call it via a known std method, not
  via a generic of our own)

So `iter().any` is fine because std's `any` is opaque to us — we don't
extract the closure body in a generic context. But our own
`fn verify<F: Fn(&T) -> bool>` body has to be extracted, and that breaks.

## Observations on bugs we hit

| Bug | Trigger pattern |
|-----|----------------|
| "Internal error, please file an issue" | Generic over closure with `&T` arg in a function whose body is being extracted |
| "Region ids should not be visited directly" | Cascades from the above when the function is called |
| "We don't support arrow types with locally quantified regions" | Function pointer `fn(&T) -> bool` |
| "The pushed variables and their values do not have the same type" | `Result::map_err(closure)` (likely a type-coherence issue with the closure-as-value type) |
| Hickory's "Region ids" on `read_inner` | Recursive call on freshly-created `BinDecoder<'a>` — a separate, distinct bug |

## What this means for candidate selection

Aeneas-extractable real Rust looks like:

- **Free functions and methods** taking `&T` / `&mut T` / owned args. Returns
  may be `Result<T, E>`, `Option<T>`, or owned `T`.
- **Bodies** with: `for i in 0..n` loops, `while` loops, `match`, `if`,
  early returns, `?` on plain `Result<T, E>` (no refs), `Vec::push`, slice
  indexing read/write, `slice.iter()` walks, `for x in slice`.
- **Methods of std types** invoked even with `&T`-passing closures (`any`,
  `map`, `filter`, etc.) — *if* we don't ourselves write generic functions
  over those closure shapes. The issue is body-extraction of generics, not
  use of std generics.
- **Owned recursive data structures** — `Box<List>`, etc.
- **Returning `&mut T`** via lens-style backward continuation.

What we should avoid:

- **Our own generic functions taking `Fn(&T) -> ...`** or `fn(&T) -> ...`.
- **`Result::map_err(closure)`** — until that bug is fixed.
- **Any pattern where the body of a generic closure accesses through a ref**
  if the function is generic over the closure type.
- **Recursive parsers that re-enter the recursion through a freshly-created
  borrow with the same outer lifetime** (the hickory `read_inner` shape).

## Real-code shape hunt — what to look for

The memcmp probe (`p20_bigger_realistic`) shows what we want:

```rust
pub fn compare_bytes(a: &[u8], b: &[u8]) -> i8 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    while i < n {
        if a[i] < b[i] { return -1; }
        if a[i] > b[i] { return 1; }
        i += 1;
    }
    if a.len() < b.len() { -1 }
    else if a.len() > b.len() { 1 }
    else { 0 }
}
```

This is 12 LoC, real production-shaped (memcmp / lexicographic compare),
extracts to 60 LoC of clean Lean, has a real verification surface (multiple
algebraic properties), and uses *no* problematic patterns.

The candidate hunt should look for code in real crates with that shape:
slice loops, integer comparisons, no closures, no `&T`-taking trait
methods, no recursion through fresh borrows.

## Bugs worth filing upstream

Each of these is a self-contained reproduction the Aeneas team can use:

1. `probes/p01_fn_ref_bool.rs` — generic `Fn(&T) -> bool`
2. `probes/p04_result_map_err_closure.rs` — `Result::map_err(closure)`
3. `probes/p12_concrete_fn_ref_bool.rs` — `impl Fn(&u32) -> bool`
4. `probes/p13_fn_pointer_ref_bool.rs` — `fn(&T) -> bool` pointer
5. `probes/p16_question_chain.rs` — `s.first().ok_or(...)?` chain

(Plus the hickory `read_inner` repro from the previous attempt.)
