# Schur 539: two-class repair charge

Schur S(6) >= 538 is already due to Adam McKenna (https://doi.org/10.5281/zenodo.23937655). Chen, Zhu and Long's November follow-up documents 1021 length-538 words and no 539: https://github.com/jeffchen006/Schur-Number-6/tree/5148494527df1e61e199bad21018e9a0bebbf0e0/evolve538. The new record target is 539.

Fix either of McKenna's two labeled words c on 1..538. In any extension-by-repair d on 1..539, let D be the indices in 1..538 whose colors differ from c. For j=d(539), complementary old color-j pairs {x,539-x} are disjoint and each must hit D. This charges m_j repairs in the old color j.

Choose one such pair P. Some endpoint x in P changes to k != j. Each old color-k pair {a,b} satisfying a+b=x or a+x=b (or singleton {2x}, for x+x=2x) must hit D. A vertex-disjoint collection of such blockers forces b(x,k) distinct repairs in the old color k. These do not overlap the m_j repairs. Hence
  |D| >= m_j + max_{P} min_{x in P, k != j} b(x,k).
Here b can be *any* certified packing size; optimal matching is unnecessary. The checker selects a deterministic greedy packing and verifies the witness arithmetic, color and disjointness. This is a finite, seed-specific obstruction, not a global upper bound, not a claim of exact Hamming distance, and not an improved Schur number.

| new color j | A base | A total | B base | B total |
|---|---:|---:|---:|---:|
|1|60|75|57|75|
|2|42|53|42|57|
|3|28|39|30|41|
|4|33|41|34|43|
|5|31|39|32|41|
|6|61|76|53|68|

Any 539 word differs in >=39 positions from A and >=41 from B with the labels as given. In fact, because the statement ranges over all d, the same bound applies after any permutation of its colors. No assumption of palindromicity, modular sum-freeness, or middle interval is used.

Evidence: written proof and two independent implementations of the finite calculation (JavaScript direct search and Python checker, including -O); Lean formulation of the four abstract steps in RepairCharge.lean is uncompiled at creation. The numeric table is computational, not yet a kernel certificate. No claim that the local obstruction is new in the literature. The donor words are attributed and reproduced under CC BY 4.0, unchanged; new checker and proof are separate.

Next: combine multiple forced endpoints and blocker packings via color-indexed capacity, with disjointness across each old color; generate explicit Lean certificates for the table, then search beyond the certified repair radius. A record requires a valid length-539 word checked for all triples, including x=y.
