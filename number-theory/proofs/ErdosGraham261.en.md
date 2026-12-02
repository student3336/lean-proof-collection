# Seven solutions of a fixed-length Erdős–Graham equation

Let N(k) count the tuples of positive integers (n, a₁, …, aₖ) with
a₁ < … < aₖ and n/2ⁿ = Σᵢ aᵢ/2ᵃⁱ.

**Theorem.** For every natural number t and k = 10 + 539805420t, there are at
least seven such tuples, with seven distinct values of n. All their aᵢ exceed n.
In particular, limsup N(k) ≥ 7. This does not establish that N(k) is unbounded.

## Proof and context

Start with seven length-ten solutions and write their lists of offsets as a
consecutive prefix followed by a fixed tail S. If m is the prefix length and
D = max S (or zero for an empty tail), put A = Σ_{d∈S} 2^(D−d),
B = 2^D − A, and C = Σ_{d∈S} d·2^(D−d). Clearing denominators and summing
the prefix reduces the equation to

    B·(n+m) + 2^(D+1) = 2^(m+D+1) + C.

All seven B divide Q = 926387382415495. With P = 539805420, the certificate
2^P ≡ 1 (mod Q) yields a common shift of the seven prefix lengths by Pt.
Each n is adjusted explicitly, and the resulting seven values are strictly
ordered. See [the detailed proof and certificate table](ErdosGraham261.zh.md).

The empty-tail row is the construction of [Borwein and Loring](https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf).
[Tengely, Ulas and Zygadło, Proposition 3.1](https://arxiv.org/html/2008.01501#S3)
give an infinite progression with at least five solutions, and their
Conjecture 3.3 asks if the multiplicity is unbounded ([published paper](https://doi.org/10.1016/j.jnt.2020.05.006)).
An initial screen of arXiv, [academic repository records](https://ruj.uj.edu.pl/handle/item/246478),
and [public Lean work on #261](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/261.lean)
did not locate this exact seven-solution statement. This is not a priority claim.

## Reproduce

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get Mathlib.Data.Rat.Defs Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.NormNum
lake build
bash scripts/check-proof.sh
```

The Lean toolchain and the Mathlib revision are pinned. The main declarations
are `ErdosGraham261.rational_seven_solutions` and
`ErdosGraham261.rational_arbitrarily_large_counts`. Both state the equation
over the rational numbers. The [verification log](../lean-verification.txt)
shows the standard axioms only. The GitHub Actions workflow is provided but
has not been run on GitHub.
