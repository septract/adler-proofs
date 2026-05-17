# Aeneas Test Corpus — Style Survey

**Date:** 2026-05-16

## Context

After the hickory failure, I assumed Aeneas's reach was narrower than it
actually is. The full test corpus at `~/Projects/aeneas/tests/src/` (86 files)
reveals a different picture once you correctly read the marker semantics.

## Reading marker semantics correctly

The `//@ [BACKEND] skip` marker means **skip on the listed backends**. So:

- `//@ [!lean] skip` = skip on every backend *except* lean → **the test runs on lean**.
- `//@ [coq,fstar] skip` = skip coq + fstar → **runs on lean**.
- `//@ skip` = skip everywhere.

I had read this inverted in earlier session, which is why I thought
`closures.rs`, `iterators.rs`, `slices.rs`, etc. were unsupported. They are
*not* unsupported — they are *Lean-only*.

## What the corpus actually demonstrates

### Closures (`closures.rs` → 343 LoC of Lean)

Working:
- `let incr = |i: u32| -> u32 { i + 1 }; incr(i)` — closure stored in local
- `let read = |i: usize| -> u8 { a[i] }` — closure capturing `&[u8]`
- `fn call_closure<F: Fn() -> u32>(f: F) -> u32 { f() }` — generic over `Fn`
- `x.into_iter().map(u8_id)` with a fn-pointer (not a closure)

Marked TODO / not yet working in this file:
- `FnMut` closures over `&mut [u8]` — "monomorphisation in Charon" issue
- Generic over closure with `Clone` bound — Charon issue #989

**Note:** the hickory failure was on `Fn(&T) -> bool` — closure taking a
shared reference. That specific shape isn't in this test file. So we don't
know whether it generally fails or whether `Restrict::verify_unwrap` hit
something orthogonal.

### Iterators (`iterators.rs` → 468 LoC, plus `iterators-array.rs`,
`iterators-scalar.rs`, `step_by.rs`)

Working:
- `for _ in 0..32usize {}` — range iterator
- `for _ in (0..n).step_by(2) {}` — step_by adapter
- `for i in 0..256 { dst[i] = src[i] }` — index-based copy
- `s.iter_mut(); while let Some(_) = it.next() { ... }` — manual iter_mut walk
- `data.chunks_exact(16)` — chunks adapter
- Nested iteration over a struct's array field

Commented out / not yet working:
- `array_into_iter<const N: usize>` — generic over const
- Plain `for _ in s {}` over `&[u8]` (vs. `s.iter()`)
- `iter_chunks_take` — take after chunks_exact

### Loops with recursive walks (`loops-rec.rs` → 1237 LoC of Lean)

Working — and these are the patterns I thought were broken:

- **Recursive walking of `&mut List<T>`:**
  ```rust
  pub fn list_nth_mut<T>(mut ls: &mut List<T>, mut i: u32) -> &mut T {
      while let List::Cons(x, tl) = ls {
          if i == 0 { return x; } else { ls = tl; i -= 1; }
      }
      panic!()
  }
  ```
- **Pair-walking with two distinct lifetimes:**
  ```rust
  pub fn list_nth_mut_pair<'a, 'b, T>(
      mut ls0: &'a mut List<T>,
      mut ls1: &'b mut List<T>,
      mut i: u32,
  ) -> (&'a mut T, &'b mut T)
  ```
- **Mixed `&mut` and `&` borrows over the same shape**
- **Reborrowing in a loop:** `let mut p = &mut x; loop { p = &mut (*p); ... }`
- **Loops with early returns** in many forms
- **`while let (List::Cons(...), List::Cons(...)) = (ls0, ls1)`** — pair pattern
  matching in `while let`

This means the failure mode in hickory was *more specific* than I
characterized. The pattern that broke was:

```rust
let mut pointer = decoder.clone(location);  // creates fresh BinDecoder<'a>
read_inner(&mut pointer, name, Some(name_start))?;  // recursive call on fresh borrow
```

The difference vs. the working pattern: hickory creates a *fresh* `BinDecoder`
(via `decoder.clone(location)` which returns a new struct borrowing the same
underlying `&'a [u8]`) and then borrows *that*. The working list pattern just
walks an existing pointer.

So: "recursive call on a value freshly created with the same outer lifetime
as the input borrow" is the precise broken shape — narrower than "recursive
fn taking `&mut X<'_>`".

### Slices (`slices.rs` → 71 LoC of Lean)

Working:
- `&x[0..]` — subslice from shared
- `&mut x[0..]` — subslice from mut
- `x.split_at(n)` / `x.split_at_mut(n)`
- `x.swap(n, m)`
- `Box<[T]>` from `Vec<T>` via `From::from`

### Options (`options.rs` → 343 LoC of Lean — looks like the file is
shorter than the output suggests because the output includes extracted
trait machinery)

Tested:
- `x.unwrap_or(default)`
- `x.expect(msg)`
- `x.is_some()`

NOT tested:
- `?` on `Option<&_>` (← the hickory failure pattern)
- `Option::map(|x| ...)` with closures
- `Option::and_then`
- `?` on `Option<T>` followed by another constructor

### Traits (`traits.rs` → 646 LoC of Lean)

Substantive — multiple impls, default methods, blanket impls. The structure
is heavyweight enough that traits are clearly first-class.

### What's notably absent or limited

- No `?` on `Option<&_>` test — confirmed gap
- No closures taking `&T` parameters — partially confirmed gap
- No HashMap-as-stdlib (only `hashmap.rs` which is hand-rolled)
- No generic associated types (GATs)
- No `async`
- Limited test of trait objects (`dyn.rs` is small)

## Implications for candidate hunt

The corpus shows Aeneas can handle vastly more than the AVL-shape demo
suggests:
- Closures (with concrete signatures, sometimes with generics)
- Iterators including `chunks_exact` and `step_by`
- Deeply lifetime-aware code (pair-walking with separate lifetimes)
- `for x in slice`, `for i in 0..n`
- All standard slice ops
- `Option::unwrap_or` and basic combinators

What we should still treat as risky:
- `?` on `Option<&_>` or `Option<&mut _>` (broken in hickory)
- Generic functions taking `Fn(&T) -> bool` (broken in hickory; the
  closures.rs tests use `Fn() -> u32` with no parameters)
- Recursive functions where the recursive arg is a fresh value of the
  same lifetime as the outer borrow (broken in hickory)
- Iterator combinator chains that include the `take` adapter
- Closure-taking generic functions where the closure has a `Clone` bound

## Better methodology: probe files

Rather than relying on whether a candidate "looks like" the test corpus,
we should write small Aeneas probe files for the *specific* patterns we're
unsure about. This is much faster than running charon on a full crate.

**Probe-file workflow:**
1. Write a 5-10-line Rust file exhibiting the exact pattern
2. Run `charon rustc <file.rs>` (single-file mode)
3. Run `aeneas -backend lean ...`
4. Yes/no answer in 30 seconds.

**Probe targets — patterns we're unsure about:**

1. `Fn(&T) -> bool` closure parameter (was the `verify_unwrap` shape)
2. `?` on `Option<&_>` inside a constructor (was the `peek` shape)
3. `Option::map(closure)` with non-trivial closure
4. `Result<T, E>::map_err(closure)`
5. `enumerate()` + `for (i, x) in slice.iter().enumerate()`
6. Mutable slice indexing: `slice[i] = x`
7. `slice.iter().any(predicate)` / `all`
8. Building output via `Vec::push` in a loop
9. Returning early from a `for` loop
10. `match` on tuple of two `&mut` args

Each "yes" expands the candidate space; each "no" gives us a real Aeneas
limitation worth recording.

## Update to scoping doc

The earlier scoping doc's "Aeneas demonstrably fails" section is too
sweeping. The hickory failures are real but narrower than I'd written.
Specifically:

- ~~"Generic function with closure parameter"~~ → narrow: `Fn(&T)` shape
  *might* be the issue; `Fn()` and concrete closures clearly work.
- ~~"`?` on `Option<&_>`"~~ → confirmed gap, even in test corpus.
- ~~"Recursive function taking `&mut X<'_>`"~~ → wrong; only fails when
  the recursive arg is *freshly created* with the same lifetime.

I'll incorporate these refinements into the candidate doc rather than
rewriting the scoping doc.
