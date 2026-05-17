# Candidate Verification Targets

**Date:** 2026-05-16

## Selection criteria recap

From `2026-05-16_probe_results.md`: an Aeneas-extractable real Rust function
must avoid (in its own body):
- Closures or fn-pointers taking `&T` arg (`Fn(&T)`, `fn(&T)`, `impl Fn(&T)`)
- `Result::map_err(closure)`
- `?` on `Result<&T, E>` chains
- Recursion through a freshly-created `&mut X<'a>` borrow

Allowed: slice loops, mutable indexing, integer arithmetic, `match`,
early returns, `Vec::push`, `for x in slice`, `for i in 0..n`, owned-arg
closures, `&self` methods, std method calls (even with `&T` closures since
those are opaque).

## Candidates (7, ranked by tier)

### Tier A — clean shape, real production use

#### A1. `adler::Adler32::{from_checksum, checksum}`
- **Crate**: `adler` (jonas-schievink/adler). `forbid(unsafe_code)` at root.
  Used by `miniz_oxide`, `flate2`, `png` — every Rust DEFLATE consumer.
- **Functions**: ~9 LoC total.
  ```rust
  pub fn from_checksum(sum: u32) -> Self {
      Adler32 { a: sum as u16, b: (sum >> 16) as u16 }
  }
  pub fn checksum(&self) -> u32 {
      (u32::from(self.b) << 16) | u32::from(self.a)
  }
  ```
- **Body shape**: pure bit ops on Copy types. `&self` method.
- **Aeneas risk**: very low.
- **Lean property**: roundtrip `from_checksum(s).checksum() == s` for all
  `s: u32`. Textbook example.
- **Charon flags**: `--start-from adler::Adler32::checksum,adler::Adler32::from_checksum --opaque adler::algo`

#### A2. `crc32fast::combine::multiply`
- **Crate**: `crc32fast` (srijs/rust-crc32fast). ~50M downloads/month, used
  by `flate2`, `png`, etc. Crate root has SIMD-unsafe in other modules but
  `combine` is pure-safe.
- **Function**: ~8 LoC.
  ```rust
  fn multiply(a: u32, mut b: u32) -> u32 {
      let mut p = 0u32;
      for i in 0..32 {
          p ^= b & ((a >> (31 - i)) & 1).wrapping_neg();
          b = (b >> 1) ^ ((b & 1).wrapping_neg() & POLY);
      }
      p
  }
  ```
- **Body shape**: `for i in 0..32` on u32 with bitwise arithmetic. No slices,
  no allocations, no closures.
- **Aeneas risk**: very low — exact tutorial shape.
- **Lean property**: GF(2) polynomial multiplication. Commutativity
  `multiply(a, b) == multiply(b, a)`. Reduces to bit-vector reasoning.
- **Charon flags**: `--start-from crc32fast::combine::multiply`.

#### A3. `fnv::fnv_hash`
- **Crate**: `fnv` (servo/rust-fnv). ~30M downloads/month. The standard
  Rust FNV hash crate. No `unsafe` in `lib.rs`.
- **Function**: ~10 LoC.
  ```rust
  pub const fn fnv_hash(bytes: &[u8]) -> u64 {
      let mut hash = INITIAL_STATE;
      let mut i = 0;
      while i < bytes.len() {
          hash ^= bytes[i] as u64;
          hash = hash.wrapping_mul(PRIME);
          i += 1;
      }
      hash
  }
  ```
- **Body shape**: `while i < n` over `&[u8]`, slice index read, integer arith.
- **Aeneas risk**: very low.
- **Lean property**: `fnv_hash(empty) == INITIAL_STATE`; functorial step:
  appending byte `b` transforms hash by `(h ^ b) * PRIME`.
- **Charon flags**: `--start-from fnv::fnv_hash`.

#### A4. `crc32fast::baseline::update_slow`
- **Crate**: same as A2.
- **Function**: ~9 LoC + 256-entry constant table.
  ```rust
  pub(crate) fn update_slow(prev: u32, buf: &[u8]) -> u32 {
      let mut crc = !prev;
      for &byte in buf.iter() {
          crc = CRC32_TABLE[0][((crc as u8) ^ byte) as usize] ^ (crc >> 8);
      }
      !crc
  }
  ```
- **Body shape**: `for &byte in buf.iter()` (Copy item, owned-arg variant).
  Constant table lookup, integer arith.
- **Aeneas risk**: low. `for &byte in buf.iter()` may need testing — if it
  trips, rewrite probe to confirm the `for i in 0..n` form behaves the same.
- **Lean property**: streaming-equivalence
  `update_slow(prev, ab) == update_slow(update_slow(prev, a), b)`. Empty:
  `update_slow(prev, &[]) == prev`.
- **Charon flags**:
  `--start-from crc32fast::baseline::update_slow --opaque crc32fast::baseline::State`

#### A5. `base16ct::lower::{encode_nibble, decode_nibble}`
- **Crate**: `base16ct` (RustCrypto/formats). RustCrypto-maintained. The
  crate has `unsafe` in `from_utf8_unchecked` for the str variants — the
  nibble helpers are pure-safe.
- **Functions**: ~12 LoC pair, branchless bit-twiddling.
- **Body shape**: pure `u8`/`u16` arithmetic on a single Copy arg.
- **Aeneas risk**: very low.
- **Lean property**: roundtrip on valid input
  `for v in 0..16, decode_nibble(encode_nibble(v)) == v`. Plus output bound.
- **Charon flags**:
  `--start-from base16ct::lower::encode_nibble,base16ct::lower::decode_nibble`.
  Hard `--exclude` on the str/str_unsafe paths.

### Tier B — slightly riskier or less compact

#### B1. `hex-literal::{next_hex_char, next_byte}`
- **Crate**: `hex-literal` (RustCrypto/utils). Used by all RustCrypto tests.
- **Function**: ~28 LoC, two functions.
- **Body shape**: `while pos < string.len()`, `match` on byte ranges, no
  closures, explicit `match Option`.
- **Aeneas risk**: medium. The `panic!` arms (on invalid input) are handled
  fine by Aeneas, but the `const fn` markers may interact with Charon. Worth
  a quick probe.
- **Lean property**: For valid hex bytes,
  `next_byte(b"ab", 0) == Some((0xab, 2))`; inversion against an `encode_byte`
  reference model.

### Tier C — would need invasive surgery

#### C1. `leb128::{write::unsigned, read::unsigned}`
- **Issue**: uses `io::Write`/`io::Read`. The body is pure encode/decode but
  the trait surface is the API. Charon won't translate the `Write` impl
  bodies; we'd need a non-trait wrapper. Per user's no-modification rule
  this is out unless we vendor a fork.

## Recommendation

**Start with A1 (`adler` roundtrip)**. Cleanest property, smallest code,
strongest provenance. If it works end-to-end (Charon → Aeneas → Lean
build → proof), we have proof of concept and a methodology for the others.

**Then A2 (`crc32fast::combine::multiply`)**. Pure for-loop GF(2)
multiplication. Different shape from A1 (loop vs. straight-line), different
property (commutativity vs. roundtrip).

**A3-A5 in parallel** if those work. By that point we have 4 verified
real-crate functions across 3 crates, with 4 different verification flavors.

**B1 only after A-tier is done** — the `const fn` interaction is a real
unknown.

## Outstanding question: minimal fixes for failing patterns?

The user asked about minimal fixes for hickory-class failures. See
`2026-05-16_aeneas_workarounds.md` for analysis.
