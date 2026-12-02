# Lean-verified small results in number theory

| Result | Scope | Proof |
|---|---|---|
| Seven distinct solutions at each length in an infinite progression | Partial bound toward Tengely–Ulas–Zygadło Conjecture 3.3 | [English](proofs/ErdosGraham261.en.md) · [中文](proofs/ErdosGraham261.zh.md) · [Lean](ErdosGraham261.lean) |
| Sharp density 9/16 for a restricted family of reciprocal-sum-free sets | All odds included, even members restricted to 4 mod 8; no periodicity assumption. Not the full Erdős Problem #302. | [English](proofs/Erdos302LayerTwo.en.md) · [中文](proofs/Erdos302LayerTwo.zh.md) · [Lean](Erdos302LayerTwo.lean) |

## Reproduce

Install [elan](https://github.com/leanprover/elan) and run:

```sh
lake exe cache get Mathlib.Data.Rat.Defs Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.LinearCombination
lake build
bash scripts/check-proof.sh
```

Lean 4.19.0 and all Lake dependencies are pinned. The local build and
axiom audit passed. The collection workflow runs the same checks; see the Actions tab for current results. See [verification log](lean-verification.txt).
