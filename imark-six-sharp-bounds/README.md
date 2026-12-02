# Six exact convergence times for i-Mark

For a heap of size $n$, a move removes one token or divides the heap exactly by a member of $D$. Start at any heap with a guess for its Sprague–Grundy value. At each subsequent heap, take the mex using the guessed value of the subtraction follower and the true values of the division followers. The smallest number of updates that always recovers the true sequence is as follows.

| Division set | Exact time | Upper bound in Table 1 of Nivasch–Rubinstein | Start with a disagreement one step earlier |
|---|---:|---:|---:|
| {2,3} | 10 | 64 | 60 |
| {2,5} | 10 | 23 | 46 |
| {3,4} | 14 | 149 | 795 |
| {3,5} | 13 | 231 | 5781 |
| {4,5} | 18 | 406 | 5768 |
| {2,3,5} | 12 | no proven entry | 28066 |

The six numbers in the second column were reported experimentally by Gabriel Nivasch and Oz Rubinstein. The results here give all-start upper bounds and sharp lower witnesses in Lean. For every witness the two legal seeds are 0 and 1. The upper bound allows every natural seed. The proof uses the paper's convergence model and a local rule for when every trajectory is forced to zero. [Original paper, §§2–4](https://arxiv.org/html/2503.23196v1#S4) · [Journal version](https://doi.org/10.1016/j.tcs.2025.115557)

[Download the full source archive](source.zip) and extract it before running the commands below.

## Verify

Install Lean 4.16.0 and Python 3.9 or later. With elan and Python installed, run the following in the extracted repository root.

```sh
elan toolchain install leanprover/lean4:v4.16.0
python3 verify.py
```

The verifier checks the compiler version, creates an empty directory for compiled objects, builds every Lean source with warnings as errors and prints the axiom dependencies of 18 exported statements. An optional `--jobs 1` setting reduces concurrent memory use. The only Lean dependency is the standard library distributed with the pinned compiler. The repository needs no external SAT solver, precomputed object files or network access once the compiler is installed.

## Read the proof

- [Chinese mathematical proof, including a worked residue class](PROOF.zh.md)
- [Prior work, search coverage and related results](SEARCH.zh.md)
- [All six recovery theorems and the axiom audit](source.zip)
- [Local synchronization and affine division rules](source.zip)
- [Correctness of finite tables used only for the lower witnesses](source.zip)
- [Recorded clean verification](verification.txt)

`IMark.lean` contains the game definitions and the earlier result for even divisor sets containing 2. The latter already covers the experimental row {2,4}. The earlier three-divisor package established a bound from 12 to 16 using the same lower witness. Here the new upper proof closes that interval at 12. The six rows here are separate from the even-divisor classification. `Case*.lean` combines the residue proofs with finite witnesses. Each `Residues*/` directory contains ordinary Lean proofs over arbitrary natural parameters. Each `Witness*.lean` contains a finite table whose recurrence is proved inside Lean.

The GitHub Actions workflow runs the same verification command on push and pull request. The recorded run was performed locally.
