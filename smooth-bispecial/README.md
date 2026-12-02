# A counterexample to the all-bispecial height separation statement

Conjecture 1.3 of Cassaigne and Henry's [arXiv:2603.10733v6, §1.3.2](https://arxiv.org/html/2603.10733v6#S1)
defines the length extrema over bispecial smooth words. Under their Definition
1.4 (allowing strong, neutral, and weak bispecial words) and finite derivative
Definitions 1.7–1.9, the inequality fails between heights 5 and 6:

| Word | Exact height | Length | Type |
| :--- | ---: | ---: | :--- |
| `1211212211211221211211221221` | 5 | 28 | strong |
| `121121221221121122121121221` | 6 | 27 | neutral |

Thus the maximum at height 5 is at least 28 and the minimum at height 6
is at most 27; no full enumeration of either height is needed. The result is
about the displayed **all-bispecial** wording in v6. It does **not**
refute a claim restricted to strong bispecial words (the smaller witness is
neutral), the root-empty tree statement in their Section 3, or the separate
complexity conjecture. It does not assert that Weakley’s 1989 original
used the same scope.

## Verify

Use Lean 4.19.0 (`lean-toolchain`), standard library only. Run `bash verify.sh`.
The script runs Lean directly on the source and audits all four headline
declarations. GitHub Actions configuration is included but has not been run
on a remote repository.

- `SmoothBispecial.literal_counterexample` checks that both witnesses are
  bispecial and computes their exact heights and lengths.
- `SmoothBispecial.not_all_bispecial_separation` proves the negation of the
  all-bispecial separation statement.
- `SmoothBispecial.big_strong` and `small_neutral` check the type distinction.
  For the only failed two-sided extension of the 27-letter word, the
  derivative cascade actually reaches an undefined step; it is not merely
  a failed bounded search.

Prior-art screen (2026-12-02): checked current arXiv v6, the linked 1989
[Weakley bibliographic record](https://dblp.org/rec/journals/jct/Weakley89),
scholarly queries using the title and DOI, and public GitHub results, including
queries for the literal words and negative results. No matching public
counterexample was found in those results. The full original Weakley text
was not used to attribute the precise scope. Absence from the search does not
establish priority.
