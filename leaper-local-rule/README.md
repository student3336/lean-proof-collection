# Wall obstructions and a finite window for the planar leaper local rule

Let \(G\) be the Sprague–Grundy function for the planar subtraction game with
moves \(u=(a,b)\), \(v=(b,a)\), and \(u+v\). Put \(p=2ma+b\), \(r=2mb+a\),
\(W=r-p\), and \(q=p+r\). Chakrawar's Conjecture 2 predicts \(G(x+p,y+r)\)
on the strip \(0<x-y\le W\) from the four values at the point and its three
successors, away from the coordinate axes.

This project proves two related results, **not the conjecture as stated**:

1. **Explicit wall obstruction, \(m=15\).** For every positive integer \(a\)
   and every \(29a\le b\le30a\), the point
   \((x,y)=(30b-28a,\;b+29a-1)\) is in the conjectured strip and has all
   three legal moves. The values at the point and its three successors,
   in move order, are \((3;0,2,1)\). The rule predicts 1; the translated
   value is 2. Consequently no threshold independent of \(a,b\) works,
   even with \(a\ge4\) and \(m=15\) fixed. Any cutoff in \(y\) for an
   individual such game must be at least \(b+29a=p-a\). No claim that
   \(p-a\) suffices is made.
2. **Conditional finite-window equivalence.** Assume the translation
   law (A) and diagonal band period (B) from the same paper, and
   \(r-p>b-a\). For any cutoff \(R\ge2p+a+b\), the local rule holds
   for the entire strip with \(y\ge R\) if and only if it holds at
   the \((p+r)(r-p)\) points satisfying \(R\le y<R+p+r\) in that
   strip. This is a reduction, not verification of the window.

The first result classifies the downsets of accumulated moves \((i,j)\) by
the inequalities \(ia+jb\le x\) and \(ib+ja\le y\). At the original
point the maximum allowed columns in rows 0 and 1 are 29 and 28.
At the translated point they are 31 in rows 0–2, 30 in rows 3–30,
and 29 in row 31; the single entry \((32,0)\) is present exactly
when \(b<30a\). Lean checks the recurrence on these three constant
size tables and proves the link to the original game.

For the second result, in the upper half of the strip at distance
between \(W\) and \(2W\) from the diagonal, subtract \((p,r)\), apply
(B) in the nearer band, and use (A) again. Symmetry extends this to
both halves. Every point involved in the rule at \(y\ge2p+a+b\) is
within this enlarged band and far enough from the axes.

## Reproduction

Use the pinned Lean 4.19.0 toolchain. From the repository root run
`./verify.sh`. No Mathlib or external packages are needed. Lean
checks the emitted table entries with kernel reduction; Node.js is
needed only if regenerating them via `node gen-certificate.js`.
The script prints and checks the axioms of
`Leaper.finiteStrip_iff`, `LeaperWall.failure_at_p_minus_a_minus_one`,
and `LeaperWall.no_absolute_wall_cutoff`. The provided workflow has
not been run on GitHub.

## Sources and search scope

Shubham Hemant Chakrawar, *Nim-values of two-move and symmetric
three-move vector subtraction games, with machine-checked proofs*,
[Hexagon 2611.01142v1, Theorem 10 and Conjecture 2](https://hexagonmath.org/2611.01142v1).
His [repository](https://github.com/ChakrawarShubham/leaper-subtraction-games-lean/tree/8288c79f97f5d23dcd1bed6519f38bd6ecc74734)
documents the conjecture, its experiments and the already proved
finite-window reduction for (A) and (B). The latter is different
from the conditional local-rule reduction above. Checked arXiv,
Hexagon, scholarly title and citation searches, and public GitHub
(including the author's current proof and experiment files) on
2 December 2026 UTC. These searches did not identify the stated
wall obstruction or the conditional local-rule reduction; they
do not guarantee priority.
