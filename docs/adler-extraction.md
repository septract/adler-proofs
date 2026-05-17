# Adler extraction patches

Two semantics-preserving edits to `deps/adler/src/algo.rs` are required for
Aeneas to extract `algo::Adler32::compute`. Without them, Aeneas either bails
with `Could not match the contexts` (the `chunks_exact().remainder()`
consume-then-iterate pattern) or generates ill-typed Lean referencing a
missing `zip` field on the `Iterator` trait.

## Patch 1: `chunks_exact` + `remainder()` → `split_at` + `chunks_exact`

The original iterates the `ChunksExact` iterator after calling `.remainder()`
on it, which Aeneas's symbolic interpreter can't model (consuming the iterator
to retrieve the remainder, then iterating, requires tracking borrow state it
doesn't have). The rewrite computes the split point explicitly via `split_at`
before any iteration. Both forms produce identical slices.

## Patch 2: `AddAssign` `iter_mut().zip(iter())` → range `for`

Aeneas's Lean library models `Iterator` without a `zip` field. The original
code uses `self.0.iter_mut().zip(other.0.iter())`, which Aeneas tries to
extract by generating a `zip` clause in the trait instance — referencing a
field that doesn't exist, so the generated `Funs.lean` is ill-typed. The
range-loop form `for i in 0..4 { self.0[i] += other.0[i]; }` avoids `zip`
entirely. The two forms touch indices 0..3 in order, write the same values,
panic on the same inputs (i.e. never, for length 4) — semantically identical.

## Applying

```bash
cd deps/adler
git apply ../../docs/adler-extraction.patch
```

## Reconstructing from scratch

```bash
git clone https://github.com/jonas-schievink/adler.git deps/adler
cd deps/adler
git checkout a94f525            # release 1.0.2 (matches the patch's base)
git apply ../../docs/adler-extraction.patch
```

## Re-extracting after a change

```bash
cd deps/adler && charon cargo --preset=aeneas --dest-file=../../out/adler.llbc
cd ../..
aeneas -backend lean -loops-to-rec out/adler.llbc \
       -dest proofs -subdir Adler -split-files -namespace Adler
```

The `-loops-to-rec` flag is required: it produces `partial_fixpoint` recursive
definitions (what the proofs target). Without it, Aeneas emits the
`loop`-combinator style instead and the proofs break.
