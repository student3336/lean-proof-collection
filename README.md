# Lean proof collection / Lean 证明合集

Each entry states the result actually proved. Partial bounds, conditional
results, and counterexamples should not be read as resolutions of broader
conjectures. The linked project notes give the original problem sources,
prior-art scope and reproduction commands.

| Project | Verified claim |
|---|---|
| [Number theory](number-theory/) | Seven distinct solutions on an infinite progression of lengths toward Erdős–Graham #261; sharp density 9/16 for a restricted family in Erdős #302. Neither solves the full problem. |
| [Planar subtraction games](leaper-local-rule/) | Necessary growth of a wall cutoff for a local rule, and a conditional finite-strip reduction. Not a disproof of the conjecture with a parameter-dependent cutoff. |
| [Smooth words](smooth-bispecial/) | Heights 5 and 6 admit a 28-letter/27-letter counterexample to the all-bispecial wording; it uses a neutral word and does not refute the strong-only variant. |
| [i-Mark, even divisor sets](imark-even-divisors/IMark-proof-zh.md) | Exact 5/6/7 classification for finite even divisor sets containing 2, with subtraction by 1. |
| [i-Mark, six exact bounds](imark-six-sharp-bounds/) | With subtraction by 1, exact bounds 10, 10, 14, 13, 18 and 12 for division sets {2,3}, {2,5}, {3,4}, {3,5}, {4,5}, {2,3,5}. The exact 12 supersedes the earlier 12–16 interval. Full Lean sources and verifier are in [source.zip](imark-six-sharp-bounds/source.zip). |
| [i-Mark, subtract 2 / divide by {2,3}](imark-subtract2-23/) | Exact uniform convergence offset 14. |
| [i-Mark, subtract 2 / divide by {3,4}](imark-subtract2-34/) | Verified bounds 18 ≤ C ≤ 22, not exactness. |
| [i-Mark, subtract 3 / divide by {2,3}](imark-subtract3-23/) | Exact uniform convergence offset 24. |
| [Cellular automaton 56528](https://github.com/student3336/ca56528-lean-proof) | Sharp finite-ring transient max(0,N−4), in its existing standalone repository. |

## Verification

Each project uses its pinned Lean toolchain (4.16.0 or 4.19.0);
the number-theory project also pins Mathlib. The collection's
[Actions](https://github.com/student3336/lean-proof-collection/actions) runs the bundled proof checks independently.
The original verification logs record the package-level checks.
