# Moving centres and the cost of exact counting

Fix an r-uniform family F on n points with matching number at most s.
The rank-two argument below proves the classical Erdős–Gallai matching
theorem. The higher-rank results give simultaneous constraints and an
exact limitation on one way of combining them. The unrestricted higher-rank
intermediate range remains unresolved by this package.

## A degree proof in rank two

[Moving.lean](Moving.lean) proves the maximum, the equality classification
and a quantitative bound. First enlarge F to a maximal admissible family.
Each missing pair xy then has an s-matching disjoint from x and y.

All neighbours of x and y lie on this matching. Within one matching edge
the two vertices cannot use different neighbours, since replacing the
edge by those two pairs would enlarge the matching. Thus

    deg(x) + deg(y) ≤ 2s.

The same exchange works in every rank for two disjoint (r−1)-sets outside
an s-matching. Their completion counts sum to at most sr.

Choose a vertex x of largest degree among the nonuniversal vertices. Let
D = max(s, deg(x)) and t = 2s−D. Enlarge its closed neighbourhood to a
set B of D+1 points. Every vertex outside B has degree at most t, by
the missing-pair inequality when D > s and by maximality of the chosen
degree otherwise. Counting all pairs inside B and summing exterior degrees
gives the first inequality below. The second is the chord of a quadratic.

    |F| ≤ binom(2s+1−t,2) + (n−2s−1+t)t
        ≤ max(binom(2s+1,2), binom(n,2) − binom(n−s,2)) − 3t(s−t)/2.

At equality t = 0 gives a clique. At t = s all nonuniversal vertices have
degree at most s. If fewer than s vertices are universal, put all of them
and both ends of a missing pair in a set of s+1 points. The exterior
degree bound still holds, but the internal count is now strict. Therefore
a full s-star is present. Equality gives exactly that star.

See **MovingEMC.graph_gap**, **classification** and **maximum**. The
classification is for the original family. At maximum, saturation cannot
have added an edge.

## One permutation for all rows

[Mixed.lean](Mixed.lean) assigns each row a fixed core and a random cell
from a common pool. All cores are disjoint, avoid the pool, and may be
empty. One permutation of the pool moves all initially disjoint cells.
A row is live if its core and cell together contain *any* edge of F.
At most s rows can be live. Averaging proves **MixedEMC.mixed**.

For a pool W, a disjoint core C and integer q, write A for the number of
q-subsets X of W such that C ∪ X contains an edge. Write H for the
number of absent r-sets in W. Reserve a matching of g edges outside C ∪ W
and set d = s−g. Use d unanchored cells of size r and one cell of size q
with core C. Whenever dr+q ≤ |W|, **reserved** gives

    binom(|W|,r) A ≤ d binom(|W|,q) H.

Taking q = 0 and a core containing an edge gives the clique charge. A
singleton core and q = r−1 give a star link. Larger cores include edges
meeting several centres at once. For g = 0, |W| = (s+1)r−1 and q = r−1
the inequality simplifies to A ≤ H. Different edges can share the same
tail, so this alone does not count all exterior edges.

## Compatibility across moving tests

Each test i may choose its own matching, core, pool and tail size. Give it
integer weight wᵢ. Its score is the weighted left side above. An r-set e
has load ℓ(e) equal to the sum of wᵢ dᵢ binom(|Wᵢ|,qᵢ) over pools containing e.
With capacity L > 0 and N = binom(n,r), **conditioned** gives

    total score ≤ L (N−|F|) + Σ_e max(0, ℓ(e)−L).

The sum runs over the whole layer. **certificate** states the sufficient
payment inequality for the full EMC maximum. No theorem here constructs
that payment for every admissible family.

## Sharp obstruction for this certificate

On n = (s+1)r+1 with r ≥ 2 and s ≥ 1, take the clique on n−2 points.
The smallest possible maximum number of reserved edges among active tests
certifying its exact size is **s−1**.

1. **pin** shows that an exact score needs a tight positive test covering
   every missing edge. Take an edge containing both omitted points.
2. In a covering pool of size m the missing fraction is
   1 − binom(m−2,r)/binom(m,r). With d slots left we have
   dr ≤ m ≤ (d+1)r+1. For d ≥ 2 the fraction is strictly greater than
   1/d, whereas the live probability cannot exceed one. Such a test
   cannot be tight. Positive load excludes d = 0. **forcedDepth** gives d = 1.
3. **cliqueSaturated** and **attain** give the converse. Every missing
   edge admits a disjoint s-matching. Reserve s−1 edges, take the last
   as core and the missing edge itself as pool, with q = 0. One such
   test per missing edge gives unit load there and zero elsewhere.

The last construction presupposes the list of missing edges. It proves
sharpness of the depth requirement, without supplying a lower bound for
the length of that list. The depth restriction applies to the displayed
weighted certificate, not to other proof methods.

Run `bash check.sh` to rebuild, audit axioms and replay each module.
