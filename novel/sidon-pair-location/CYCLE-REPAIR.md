# Interior Sidon cores: exact cycle elimination

Stacked on certified PR #67 at bc0d90fd72e3de82d9036dde691690cda351272e.
The new target is not a numerical example or another sufficient exterior
condition. It removes the exterior and no-subset-mean restrictions from
the exact mixed-collision reduction.

Given a finite strong Sidon list A and x not in A, use the existing
normalized mixed certificates x+h=b+c (diagonal b=c included). An old
label occurs as head of at most one certificate and as tail of at most one.
A residual is any duplicate-free list of valid certificates.

## Theorem (complete finite reduction)
For every nonempty residual L, an exact strictly smaller residual R and
positive integer cost c exist with
    Budget(L,k) iff c <= k and Budget(R,k-c)
for every natural k. In a leaf state use the earlier exchange theorem
with c=1. Otherwise every vertex has a predecessor and at most one
successor. Choosing a predecessor gives an injection of L into itself,
hence a permutation. The directed edges are exactly its inverse graph.
Extract a closed orbit by finite exhaustion of a distinct path.
Every adjacent vertex is in this orbit: closure and injectivity exclude
incoming and outgoing cross edges. A leafless orbit has at least three
vertices. Its exact cost is ceil(length/2), because every deleted label
hits at most two certificates and consecutive disjoint pairs yield a
cover attaining the lower bound. Splitting an arbitrary label cover
across this isolated component preserves the remaining budget exactly.

The new Lean source derives this orbit, isolation, parity cost and
universal exact reduction; the final recursive theorem derives an exact
cost. The midpoint condition for full insertion is handled by the
already certified PR #36 (two possible midpoint endpoints and the
residual mixed costs). This result is an exact structural reduction,
not an executable complexity claim. No main Sidon conjecture resolution.

## Stronger sharpness construction (written, finite tests)
For any m>=3 set x=2^(m-1) and A={x-2^j : 0<=j<m} union {2x-1}.
In translated coordinates the old labels are -2^j and x-1.
All negative-negative sums are distinct by binary representation,
including doubled terms. Mixed sums are distinct and >=-1;
the one positive-positive sum is larger. Thus A is strong Sidon.
The negative heads -2^j for j>=1 have diagonal tails -2^(j-1),
and the remaining head -1 has tails -x and x-1. The positive head
has no certificate. This is exactly one directed m-cycle, and no
midpoint exists. Its minimum repair cost is ceil(m/2).
This shows odd-cycle parity loss and arbitrarily large cycle cores
really occur in Sidon insertion, not only in abstract graphs.
The arbitrary-length construction is written, not yet a Lean theorem.

## Evidence and provenance
Independent checker enumerates 25,406 candidates, 29,786 nonempty
residuals, 158 leafless cores (156 triangles and two four-cycles),
comparing the cycle formula against brute-force deletion covers.
It also tests the powers-of-two construction for m=3..16.
Internal novelty relative to #36/#42/#67: actual closed-orbit extraction
and its exact residual budget; no general graph theorem is assumed.
Graph-theoretic cycle covers are classical. No mathematical priority
or Palomar claim; no merge. The new head needs its own proof replay.
