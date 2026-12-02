# A sharp one-layer bound for reciprocal-sum-free sets

Call a subset of the positive integers reciprocal-sum-free if it contains no
pairwise distinct a, b, c with 1/a = 1/b + 1/c. Restrict attention to sets
that contain every odd integer and whose even elements are all 4 modulo 8.
In this class, the maximum upper density is exactly **9/16**. The upper
bound does not assume periodicity.

## Proof

For every positive odd u, the triple

    (a,b,c) = (4u, u(u+4), 4(u+4))

is pairwise distinct (b is odd, and the even members differ by 16) and
satisfies a(b+c)=bc. Since b is included, at most one of the even members
can be included. In the block starting at 32t, take u=8t+1 and u=8t+3.
This pairs the only four allowed even offsets as (4,20) and (12,28).
There are 16 odd positions, so each block contains at most 18 elements.

Equality is attained by the odds together with residues 4 and 28 modulo 32.
Indeed, a(b+c)=bc has no solution even modulo 32 with all three residues in
this set. Parity disposes of all-odd triples, triples with exactly two odd
entries, and triples where a is odd and exactly one of b,c is odd.
For an even-even pair the product is 16 modulo 32, and its sum is in
{0,8,24} modulo 32. Thus if b,c are even, neither an odd nor an even a can
give a product a(b+c) congruent to 16. In the remaining case, a and one
right-hand entry c are even and b is odd. The equality would require
(a−c)b ≡ −ac ≡ 16 (mod 32), whereas a−c is 0 or ±8 modulo 32.
There are 18 included residues per period.

For the prefix [0,N), write N=32q+r, 0≤r<32. Every admissible set has at
most 18q+r elements; the construction has at least 18q. These inequalities
give the claimed sharp upper density and a matching ordinary density.
Admissible sets do not contain 0, and the choice of endpoint convention
does not change density.

## Formalization and prior work

`Erdos302LayerTwo.rational_upper` and
`Erdos302LayerTwo.rational_sharp` use the actual rational relation. The
scaled prefix bound and the matching two-sided estimate are also checked.
Lean kernel reduction checks the finite mod-32 obstruction with `decide`;
no custom axiom or `native_decide` is used.

Before developing the proof, I searched arXiv, a scholarly literature
index, public proof repositories and GitHub with the terms “Erdős Problem 302”,
“reciprocal-sum-free”, “9/16”, “odd integers”, “4 mod 8” and “modulo 32”.
The closest records were [Erdős Problems #302](https://www.erdosproblems.com/302),
the [preprint on arXiv](https://arxiv.org/abs/2610.02945) and its
[companion GitHub result](https://github.com/uclanlp/continual-graph-memory/blob/23367c6568c344d9c4dbf59be3f39b39f5d54324/results/erdos_302.md),
and the [Hexagon removal-estimate preprint](https://hexagonmath.org/2611.00752v1).
I did not locate the same restricted theorem. This is a scoped literature
check, not a priority claim. The unrestricted finite problem already has
constructions of density at least 5/8; this result does not improve that
bound or resolve the unrestricted problem.
