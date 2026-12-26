# Exact capacity obstruction to one-shot row matching

Mechanism inspiration: Peiwei Wu and Qian Peng, *The (10,8)-problem of Brown, Erdős and Sós*, [Hexagon 2612.07701v1](https://hexagonmath.org/2612.07701v1), [MIT licensed source, pinned bb00f2d](https://github.com/zxcipo753/brown-erdos-sos-ten-eight-three-sixteenths/tree/bb00f2d3688d745272f74887b9dcff643ab083ab). Their method first closes small monotone clusters, then pairs compatible closed clusters in a single matching without cascading. This packet tests the distinct-capacity step on the actual Erdős Matching Conjecture family, using the existing #479 star / MatchingBound vocabulary; it neither imports their code nor claims an independent replay of their theorem.

Let r=k+3, n=4r+1, s=3. Fix two omitted points P and three centres C away from P. F is the complete r-uniform layer on S minus P. It admits at most three disjoint members. Its size is strictly below the three-star for every r≥3 (an exact binomial identity proves the comparison).

The escaping edges E are all r-subsets of S minus (P ∪ C). Single-centre holes H₁ are precisely absent edges meeting C at exactly one point. Each H₁ has one and only one ordered centre/tail row packet. The exact cardinality identity is

    (3r−2)(3r−1)|H₁| + (2r−1)(r−2)|E|
      = (3r−2)(3r−1)|E|.

Thus H₁ is insufficient for any capacity-one matching quantifying over all E. The exact shortage fraction tends to 2/9. This is not a choice of an incorrect extremizer; the star is strictly larger here.

| n,r,s | Escapes | Singleton holes | Shortage |
|---|---:|---:|---:|
| 13,3,3 | 56 | 51 | 5 |
| 33,8,3 | 3,108,105 | 2,555,280 | 552,825 |

The rank-three control has 57 total missing star edges, 6 multi-centre. Every escape has a disjoint singleton-centre hole, but no global distinct matching into them exists. The provided exact 56-pair matching uses every escape, distinct absent star edges, and disjointness in each escape/hole pair. It uses precisely five multi-centre holes, and no assignment of distinct holes can use fewer. Here "compatible" denotes only this explicit pairwise disjointness and resource distinctness, not simultaneous vertex-disjointness of all pairs. Resource cardinality is therefore genuinely load-bearing.

The repaired finite model does not establish the general EMC, nor does it imply the all-hole Hall condition for arbitrary admissible F. A future matching tariff must keep multi-centre hole capacity, and prove global compatibility rather than rely on local choices alone.

Proof target: `PacketMatching.lean`. Original #479 source and workflow unchanged. No donor source copied, no external priority claim.
