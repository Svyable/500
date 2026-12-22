# Eight-edge paths force a hexagon below order 98

**Statement.** Let a nonempty simple cubic bipartite graph have fewer than
98 vertices. If it has no simple cycle of length 4, 8 or 16, it has a
simple cycle of length 6. No connectedness or matching decomposition is
assumed. Equivalently, in girth at least ten and without a 16-cycle there
are at least 49 vertices per side. This is a reduction of the cubic
bipartite case of [Erdős #64](https://www.erdosproblems.com/64). The
case containing hexagons remains outside this theorem.

## Proof

Suppose there is no hexagon. Two nonbacktracking walks between the same
vertices with total length at most eight coincide. Cancel common final
edges. If anything is left, concatenation after reversing one walk gives
a nonempty closed walk without internal reversals. Its shortest nonempty
closed segment is a simple cycle of length 4, 6 or 8.

Fix x. The 384 nonbacktracking walks of length eight from x are simple.
Fix their endpoint y. If two use different first edges and different last
edges, they are internally disjoint. In fact at an internal intersection
the two prefixes or the two suffixes have combined length at most eight.
This contradicts uniqueness from x or from y. The two walks would
therefore give a simple 16-cycle.

Now every pair shares a first edge or a last edge. If two first edges
differ, those two walks share a last edge and every other walk must use
it too. Orient the whole family so its first edge is fixed. Three binary
turns specify the midpoint. From the midpoint to the opposite endpoint
there is at most one four-edge continuation by the same uniqueness rule.
Thus at most eight walks end at each y. As y differs from x and is on the
same side, 384 ≤ 8(n−1).

## Formal model and reproduction

The sides are two copies of Fin n. Counting incidences gives equal sizes
in any finite cubic bipartite graph. Number the three neighbors at each
vertex in any order, and for each incoming edge number the two remaining
exits independently. Graph records exactly these local choices. Its
cover and distinct fields ensure there are exactly two exits besides the
incoming edge. Symmetry and side change enforce an undirected loopless
relation. Cycle checks every edge, closure and pairwise distinctness
before closure. No computation on enumerated graphs enters the proof.

Run `bash check.sh` with Lean 4.36.0 binaries on PATH. The Challenge
file supplies only the specification to Comparator. Its specification-only
Challenge hole is never imported into Solution. The proof has no holes.
The script runs Lake Comparator with NanoDa and con-ron. The Palomar
service performs its own protected build and review.

## Related work

[Tranquilli](https://arxiv.org/abs/2608.02675) uses the Moore bound to
force a six-cycle below 62 vertices in the absence of 4 and 8, then an
exhaustive search to obtain a 60-vertex lower bound in the full cubic
bipartite case. [Zhuge](https://zenodo.org/records/21981786) records 70
by extending that search. Here the additional exclusion of 16 yields
the threshold 98 for forcing a six-cycle. These thresholds answer
different questions. Searches for cubic bipartite order bounds and
girth-ten results did not locate this exact argument. No priority,
external review or resolution of the full conjecture is claimed.

Research and formalization directed by Sven Hardy Benson with ChatGPT.
