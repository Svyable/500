# Atlas 339 — exact critical-size repair beyond the common top

At n=3r, fix two star centers and require two distinct, intersecting outside r-edges E,G. Write k=r−1 and j=|E\G|, so 1≤j≤r−1. The exact minimum number of omitted original two-star edges is

    2 * (C(2r−2,r−1) − C(2r−2−j,r−1)).

This is a written theorem for the set-family problem, and a Lean proof candidate for the exact critical tail-conflict graph theorem. It does not require the exceptions to be adjacent. No global matching conjecture or research priority claim.

## Why the formula is exact

Let P and Q be the sets of noncenter vertices avoiding E and G. Both have size 2k. Their k-subset layers A,B have common layer I, consisting of the k-subsets of P∩Q. A conflict between two singleton-center star tails is exactly the complement pair s,P\s or s,Q\s, because two disjoint k-sets in a 2k-set exhaust it.

Since P and Q are distinct equal-sized sets, the images J of I by P-complement and L of I by Q-complement are outside the other domain. They have |I| elements each. The remaining domain B\(I∪L) is closed under Q-complement. Match all A on one center to their P-complements on the other, then match B\(I∪L) to their Q-complements. These pairs have distinct endpoints. The total is |A|+|B|−2|I|, and any repair must omit at least one endpoint of each.

An attaining cover deletes (A\J)∪(B\L) on the false center and I on the true center. The size is the same; if an input is a satellite in J or L then its complement is common and deleted on the true center, otherwise its input is deleted. This covers all conflict pairs. Retain all double-center stars, all other single-center stars and exactly E,G. Three stars cannot be disjoint, two outside edges intersect, and the remaining possibility is exactly a conflict edge. This supplies the actual set-family construction. The general graph-to-arbitrary-ground-set transport is written, not part of the Lean endpoint.

The abstract Lean endpoint sharp_two_involutions proves the exact cover of two partial involutions whose common inputs have partners outside the other domain. The specialized endpoint sharp_critical_domains uses actual Finset powersetCard layers and Disjoint conflict. Its scope is the graph theorem, not the full set-family transport.

At r=8 and n=24 the adjacent case j=1 costs 3432 omissions. At j=7 the cost is 6862. The proof does not rely on the common-top theorem, a numerical LP, or an enumeration oracle.

Related stability context: Frankl–Kupavskii, JCTB 138 (2019), 286–313, arXiv:1607.06126. The exact restricted formula has not been cleared for priority. AI-assisted; no third-party proof code copied.

Run bash check.sh with pinned Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The independent finite replay verifies all separations through rank six. No certification claimed before exact-head success.
