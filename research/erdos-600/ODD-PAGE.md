# Retaining the integer degree moment at n = 6b − 1

The quarter-density page-deficit proof in #405 can preserve one more
quantity: the degree second moment. Write A for the oriented edge
count, T for oriented page count, Q for the sum of squares of degrees,
P for sum of (b−pages)*pages over all oriented edges at page cap b.

    n*T + 3*P + 6*b*Q ≤ 6*b*T + 3*b*n*A,   T≤b*A.

This is the retained triangle identity plus the degree-moment identity,
with no density premise or discarded degree slack. For n=2h+1 let

    D=Σ[(d−h)(d−h−1)].

Each term is nonnegative and vanishes exactly at d=h,h+1. The natural
version uses two truncated products. Exact integer identity:

    Q+n*h*(h+1) = n*A+D.

Put n+1=6b. The retained budget becomes

    3*b*n*A + 6*b*D + 3*P ≤ 6*b*n*h*(h+1)+T.

Since T≤b*A and b>0:

    (3*n−1)*A ≤ 6*n*h*(h+1).

For b=1,2 (n=5,11), even A cannot reach the quarter-density threshold,
and the existing #405 upper bound is attained: f(5)=2, f(11)=3.
For b=3,4 (n=17,23), the envelope forces A=146 or A=266 respectively if
a cap-b witness is dense enough at all. It does not establish existence.
For n=17 the retained defect reduces to 18D+3P≤132. These are useful
finite search restrictions, not claims about all remaining residues.
The envelope stops contradicting density once b≥3; independent controls
verify this for b up to 99 (the algebraic crossing is n²−12n+3≥0).

The original residue-four theorem and proof file are unchanged.
Classical Edwards/Khadzhiivanov–Nikiforov/Bollobás–Nikiforov counting
mechanism credited; the new ingredient is keeping the integer degree
slack, not reasserting the classical book bound. No priority claim.

## Induced-four-set refinement

The elementary local identity is exact: for a fixed triangle its
three page counts plus its three neither-endpoint counts equal n plus
twice the number of vertices seeing all three or none of that triangle.
Let M count ordered triangles together with such a vertex. For an
undirected loopless list graph, each K4 contributes 24 and each induced
triangle-plus-isolated vertex contributes 6. The local identity yields

    n*T+2*M+3*P+6*b*Q ≤ 6*b*T+3*b*n*A.

The 8·K4+2·K3-isolated terms after dividing by six are the classical
Bollobás–Nikiforov slack (Theorem 1, arXiv:math/0405080). The new odd
integer combination is

    3*b*n*A+6*b*D+3*P+2*M ≤ 6*b*n*h*(h+1)+T.

Consequently a candidate at n=17 must satisfy 18D+3P+2M≤132, and
at n=23 must satisfy 24D+3P+2M≤512. The plain envelope and exact n=5
and n=11 theorems are recovered by discarding nonnegative M. These
are graph-wide constraints, not a solver claim about n=17 or n=23.
Python independently checks the induced-four-set count and inequality
for every labelled graph on 3–5 vertices; the Lean theorem keeps the
ordered incidences directly rather than relying on that enumeration.
