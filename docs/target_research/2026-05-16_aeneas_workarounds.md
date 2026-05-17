# Minimal-Fix Strategies for Aeneas-Failing Patterns

**Date:** 2026-05-16

The user has prohibited modifying target source code. But there's a real
question: when a pattern Aeneas can't handle blocks an otherwise good
target, what's the minimal intervention that doesn't violate the spirit of
"verifying the actual code"?

This doc enumerates options from least invasive to most, for the three
failure classes we've hit.

## Failure 1: `Fn(&T) -> bool` closures (hickory's `verify_unwrap`)

### Option A: `--opaque` the offending helper, model it in Lean

Charon's `--opaque <pattern>` keeps the function's *signature* but treats
its body as opaque. Aeneas then generates a stub in
`FunsExternal_Template.lean`. We hand-write a Lean model.

**Pros**: zero source modification. The target function (`read_inner`) sees
`verify_unwrap` as having the signature it actually has, and we prove
properties about `read_inner` against our model of `verify_unwrap`.

**Cons**: we're trusting our model of `verify_unwrap`. The Lean model must
match Rust semantics exactly; if it doesn't, the proof is meaningless.

For `verify_unwrap`, the Lean model is dead simple:
```lean
def Restrict.verify_unwrap {T : Type} (self : Restrict T) (f : T → Bool) :
    Result (Result T T) :=
  if f self.0 then ok (.ok self.0) else ok (.err self.0)
```

The trust delta is one line. This is *not* hacking the target — it's
verifying the target against a Lean spec for one of its dependencies. Same
moral status as opaque-modeling `Vec::push`.

**Verdict**: legitimate. The "no source mods" rule should permit this. We
should treat the boundary at the trait-impl level.

### Option B: Try Charon's monomorphization

The `--monomorphize` flag may eliminate some generics-over-closure paths by
specializing them at call sites. If `read_inner` is the only caller of
`verify_unwrap` with a specific closure, monomorphization might inline it
past the point where Aeneas chokes.

**Risk**: untested for this specific pattern. Could just move the failure.

### Option C: File the bug, don't work around it

`verify_unwrap` is a 3-line function. The Aeneas team can probably fix the
generic-over-`Fn(&T)` case. We have a clean repro
(`probes/p01_fn_ref_bool.rs`). If we file the bug, hickory becomes tractable
when the fix lands.

**Verdict**: parallel with Option A. We can opaque + model now, and replace
with the real translation once Aeneas fixes the bug.

## Failure 2: `?` on `Result<&T, E>` chains (hickory's chained `?`)

### Option A: `--opaque` the helper that does the chained `?`

Same as above. We model the helper's effect in Lean.

### Option B: Charon's `--ops-to-function-calls` / `--reconstruct-fallible-operations`

These flags change how Charon lowers control flow. Worth probing whether
they affect the failure.

### Option C: Lift to a smaller surface

If the chained-`?` pattern is in a small leaf function, the model can be
written by hand more confidently than for a complex one.

## Failure 3: Recursion through fresh `&mut X<'a>` (hickory's `read_inner`)

### Option A: `--opaque` the entire recursion

This kills the verification target. Pointless.

### Option B: Manual recursion unrolling via `--monomorphize`

If we monomorphize the recursive call, Charon may produce a non-recursive
unrolled version (with bounded depth) that Aeneas can handle. The DNS
pointer-following depth is bounded by the buffer length, so unrolling is
semantically valid (though the unrolling factor would need to be large).

**Risk**: this is closer to "hack." The unrolled version isn't what's
running in production. The proof would be against the unrolled version, not
the recursive original.

**Verdict**: marginal. Better to file the bug.

### Option C: Verify the non-recursive part

For `read_inner` specifically, the non-pointer-following path (label-only
parsing, no compression) is non-recursive. We could carve it out with a
narrower `--start-from` and verify "DNS names without pointer compression
parse correctly," then later add the recursive piece.

**Verdict**: this is just narrower scope-selection, fully legitimate. Worth
doing as a complement to filing the bug.

## Cross-cutting strategy

The cleanest division of labor:

1. **Bugs Aeneas can fix in days**: file the repro, wait, retry. Examples:
   `Fn(&T) -> bool`, `Result::map_err(closure)`, `?` on `Result<&T, E>`.
   We have minimal repros for each.

2. **Bugs Aeneas can't fix soon**: use `--opaque` + Lean model for the
   blocked helper. The target function becomes verifiable against a model
   of its dependencies. The Lean model is checked into our project alongside
   the proofs.

3. **Patterns that aren't bugs but are unsupported**: those are the
   permanent boundary of Aeneas. We avoid them in target selection.

## What this means for hickory specifically

If we wanted to revisit hickory:

1. `--opaque` `verify_unwrap` and `peek` (model them in Lean — both are
   3-line bodies, trivially modeled).
2. The recursive `read_inner` call would still hit Aeneas's region-id
   bug. Either: (a) carve out only the non-pointer path; (b) wait for
   Aeneas to fix the bug; (c) prove the recursive call's pre/post against
   the loop-body extracted form, with an unproven assumption that the bug
   isn't a soundness issue.

So: **hickory is a 50% target with workarounds**. The non-recursive
parsing path is verifiable today; the recursive path needs an Aeneas fix.

## Recommendation

Since we have viable Tier-A candidates that work *without* any workarounds
(adler, fnv, crc32fast), the right path is:

1. Land one or two of those clean targets first to demonstrate the pipeline
   end-to-end.
2. Then file Aeneas bug reports with our minimal repros.
3. *Then* if user wants, revisit hickory using `--opaque` for the broken
   helpers — that becomes a more interesting test of "verification under
   a partial trust model" rather than a frustration.

The "minimal fix" question is well-posed but the answer is: **we don't need
fixes right now, we need a working pipeline first, and the fixes are mostly
upstream's job.**
