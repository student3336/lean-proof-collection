# Sharp convergence for i-Mark({3}, {2,3})

For the subtraction–division game allowing subtraction of 3 and exact division
by 2 or 3 at positive positions, the least uniform convergence offset is **24**.
An initial **three-entry** guess may be arbitrary within the local move-count
bounds. When extrapolating, each subtraction follower comes from that guess's
trace and each division follower uses its true Grundy value.

- `IMark323.convergence`: all admissible traces agree at offsets 24, 25, 26
  for every start.
- `IMark323.correct_from24`: every admissible trace gives the true Grundy value
  at every offset at least 24.
- `IMark323.witness_values`: from start 4357, the seeds (0,0,0) and (0,0,1)
  give values 1 and 3, respectively, at offset 23.
- `IMark323.sharp24`: states the upper and sharp lower bound together.

## Verify

Use Lean **4.19.0** (pinned in `lean-toolchain`, standard library only).
From this folder run `bash verify.sh`. This builds in a fresh temporary
directory and checks the reported axiom dependencies. The optional Python 3
script `gen-witness.py` regenerates the witness data, but is not needed
for verification. Lean independently checks every table recurrence through
position 2190; no claim relies on Python output as a trusted proof.

## Proof idea

Since the only subtraction is by 3, the guessing recurrence splits into three
independent classes. In a class, advance by 3 for each transition. Queries for
division by 2 recur every two transitions, and consecutive quotients differ by
3. For division by 3, queries in the same quotient residue class modulo 3
recur every three transitions and also differ by 3. A true Grundy residue
invariant modulo 6 and a local mex bound constrain the newly queried value
using its previous value. The modulus 36 is sufficient to preserve all those
constraints on shifting an arbitrary class origin to its residue representative.
A finite proof checks that no unequal pair can survive eight transitions in
any representative. This gives the three consecutive synchronized values
starting at offset 24. The separate exact witness shows that one fewer offset
does not suffice.

## Source and scope

Nivasch and Rubinstein, *A convergence technique for the game i-MARK*,
[arXiv §2](https://arxiv.org/html/2503.23196v1#S2),
[§4 Table 1](https://arxiv.org/html/2503.23196v1#S4),
[*Theoretical Computer Science* 1057, 115557](https://doi.org/10.1016/j.tcs.2025.115557).
Their experimental value for this row (tested through one million starts)
is 24; the paper gives no proved bound in that row. A scoped search
on 2026-12-02 of arXiv, the publisher, indexed research records (including
DBLP queries) and public GitHub results did not locate an existing proof of
this precise case. The paper's experimental code and proofs for other rule
sets do not close this case. Search coverage does not establish priority.
The bundled GitHub Actions workflow runs the same script; it has not been
run on a remote repository.
