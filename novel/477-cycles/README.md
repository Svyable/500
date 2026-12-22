# Atlas 477 · The six-edge boundary for involutions

Every path is graceful. There is nevertheless a sharp obstruction to
using the involution from [ordered completion](../477-pendant/README.md)
without adding vertices.

Root a gracefully labeled tree at the vertex labeled zero. Let u(x) be
the parent of positive label x and w(x) = |x − u(x)|. The weights w
permute 1 through n. Write L for the number of nonzero leaves, r for
the degree of zero and B for the number of labels on cycles of w of
length at least three.

**[Pendant.leafPressure](Cycles.lean)** proves

    n + 2 ≤ 3(L + r + 2B)    for n ≥ 1.

The statement works directly on the parent map of any such labeling.
It only needs the range bounds on parents and differences. The
interpretation of B as a cycle count uses bijectivity. B counts labels,
not the number of cycles.

**[Pendant.pathPressure](Cycles.lean)** gives n ≤ 10 + 6B on a path,
including when zero is internal.
**[PendantGraph.barrier](Barrier.lean)** and **PendantGraph.sharp**
give the exact maximum n = 6 when B = 0. The latter includes the
SimpleGraph tree, exact edge image and maximum-degree witness.
A path in order is 1, 5, 0, 6, 3, 4, 2. The sole nontrivial weight orbit
exchanges 1 with 4.

## Proof

Let S be the off-root-neighborhood labels with w²(x) = x.
For x in S put y = w(x). Then y also belongs to S. One parent
must be x+y and the other is at least |x−y|. This includes the
fixed case x=y, where the parent is 2x. The parallelogram identity
gives u(x)² + u(y)² ≥ 2(x²+y²).

Sum and reindex by w. The parent squares of S must cover twice the
square sum of S. Relative to the full square sum, each omitted label
can save at most 2n² and each repeated parent can add at most n².
There are r+B omissions and at most L−r repeats among positive parents.
Consequently n(n+1)(2n+1)/6 ≤ (L+r+2B)n². On paths there are
no repeated positive parents and r ≤ 2.

Only n = 7, 8, 9, 10 remain for the path obstruction. [Small.lean](Small.lean)
tests fixed points and transpositions, dropping connectivity but keeping
every parent collision and both root slots. The soundness theorem shows
every true example survives the recursion. The kernel rejects all four
sizes. At six edges the explicit construction passes.

This rules out one proposed strengthening. The unrestricted Graceful
Tree Conjecture allows arbitrary weight permutations. Searches for
involutive weight permutations and square-sum obstructions in graceful
trees did not locate this exact bound. Research priority remains unconfirmed.

Run `bash novel/477-pendant/check.sh` to verify both results, compare
the four additional statements and reject a corrupted six-edge witness.
