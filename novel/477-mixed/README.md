# Unequal spiders can forbid zero at a single vertex

**Counterexample.** The spider with leg lengths 3,1,1 has a graceful
labeling, but none places zero on the first vertex of the three-edge leg.
It is smallest by edge count among spiders with at least three positive
legs of unequal lengths (at least two lengths differ).

[Arbitrary.lean](Arbitrary.lean) models any list of lengths. Label the hub
by vertex index 0 and number the legs consecutively away from the hub.
The first vertex in each leg attaches to 0 and every other vertex to its
predecessor. A labeling is bounded and injective, with injective absolute
edge differences. For q edges this forces both bijections by cardinality.
`Mixed.notAllSpiders` refutes the universal statement. `Mixed.smaller`
reduces every smaller candidate to a permutation of 2,1,1 and verifies
a witness for each vertex in each order.

For example, in the order hub, three vertices along the path, two leaves,
the labels (0,3,1,2,4,5) give weights (3,2,1,4,5). Only index 1 cannot
receive zero. The result concerns a prescribed zero. The general graceful
tree conjecture (Atlas #477) is unaffected.

## Exact classification

[Model.lean](Model.lean) specializes to one leg of length a and k others of
length n. The edge indexed by x joins x to its parent. `Mixed.Grace.full`
proves coverage of both label intervals. For a = 3, k = m ≥ 2 and n = 1,
put q = m+3. [Classification.lean](Classification.lean) proves

    Mixed.classification     Rotates 3 m 1 ↔ 3 ∣ (3+m) ∨ 4 ∣ (3+m)

`Mixed.other` handles every vertex except index 1, unconditionally.
`Mixed.infiniteFailures` gives m = 12t+2 for every natural t.

**Rigidity.** Write the four path labels as (h,0,b,c).
Weight q forces h or b to be q. If b = q and h = q−1, weight h−c
cannot occur. If b = q and h < q−1, weight q−1 forces c = 1.
For h ≥ 3 the labels h−1 and h+1 then lie on leaves and repeat a
weight. For h = 2, label 4 on a leaf repeats the first weight.
This leaves h = q. All weights except q−b and q−c already occur on
edges incident to the hub. Matching those two holes with b and |b−c|
forces one of two rows.

| Condition | Hub | Depth 1 | Depth 2 | Tip |
| --- | ---: | ---: | ---: | ---: |
| 3 divides q | q | 0 | 2q/3 | q/3 |
| 4 divides q | q | 0 | q/2 | 3q/4 |

[Obstruction.lean](Obstruction.lean) proves necessity in `Mixed.shape`.
`Mixed.centered` realizes either row by skipping the two occupied labels
when filling the leaves. Both rows work if 12 divides q.

## Positive transport for unequal lengths

[Unequal.lean](Unequal.lean) reuses the [regular spider path and block
proofs](../477-rofa/). `Mixed.unequal` permits zero at any depth d on the
distinguished leg, including the hub, when a < 2n and (a,d) ≠ (4,2).
There is no bound on k. It makes no assertion about prescribing zero on
a companion leg. The excluded pair is a limitation of this path argument.

In the alpha labeling of the distinguished path put C = floor(a/2) and
let r be its low hub label. Raising all high labels by kn reserves the
largest a differences. The k remaining blocks fit in [C+1,C+kn] if the
permutation on 0,…,n−1 starts at r+n−C−1. Thus the exact condition for
that starting value is C < r+n, since r ≤ C. `Mixed.offset` accepts
this witness-dependent inequality even beyond a < 2n. This is a sufficient
construction, with no assertion of necessity for other methods.

## Prior work

* [Brandon J. Patterson, 2017, §5.4](https://cardinalscholar.bsu.edu/server/api/core/bitstreams/b44ff232-a480-4d64-aa44-8dff4535e28c/content#page=29)
  lists the counterexample and identifies the only problematic vertex
  in Theorem 5.4.6. His Conjecture 5.4.4 explicitly excludes this family.
* The arithmetic criterion specializes van Bussel's diameter-four result
  [as reported in Theorems 2.54–2.57](https://citeseerx.ist.psu.edu/document?doi=d6e59601156bc2302697f4b35f94fdb10e0e297d&repid=rep1&type=pdf#page=28).
  Put m₁ = m and m₂ = 1. The two parameters x = 0,1 give q = 3r
  and q = 2r with r even, respectively. Our Lean proof derives the rows
  directly.
* [Rofa](https://arxiv.org/pdf/2312.16235) states the symmetric-spider
  conjecture separately in the body. That result stands. The alternating
  blocks follow [Alpar Garib's equal-length argument](https://github.com/alpargarib/solved-conjectures/blob/769916ed3a24c61862c2bfaed9095a62ef27fbab/results/symmetric-spiders/PROOF.md).
  I found no exact earlier statement of the offset lemma in the sources
  checked. No mathematical or formalization priority is claimed.

Run `./check.sh` with Lean 4.36.0 for warning-fatal compilation, nine
module replays, statement and axiom checks, two type mismatches and a
mutated labeling that must be rejected.
