# Local stability at e(16,5)

The exact value in the parent commit is 65,116. Let P be the family of subsets of a 16-point ground set with weight at least four, where three fixed points have weight two and thirteen have weight one.

**New verified result.** For a five-matching-free family F, any B in F outside P forces at least 47 members of P to be absent from F. If B contains a heavy point the lower bound is 67. Both numbers are sharp at weight-three outside members. Consequently every different maximum family is at symmetric-difference distance at least 94 from P (134 if it contains an outside member with a heavy point). This does not prove global uniqueness.

## Short proof

A weight-three B leaves weight sixteen, so any four disjoint P-sets in its complement are a partition into four weight-four blocks. Every such partition needs a deletion. A smaller outside member extends to a weight-three one: it either fits in an ordinary triple or in a heavy-ordinary pair. Relabel within heavy and ordinary coordinates.

There are two representative complements. With three heavy points and ten ordinary points remaining, partition types by heavy counts are (1,1,1,0) and (2,1,0,0); their counts are 18,900 and 4,725. Give the types weights 11 and 3, respectively. Total weight is 222,075 = 47 × 4,725. Each mixed heavy/two-ordinary block and each double-heavy block has incidence weight 4,725; each ordinary block has only 1,125. Thus ≥47 deletions are necessary.

With two heavy and twelve ordinary points remaining the counts of (1,1,0,0) and (2,0,0,0) are 103,950 and 5,775. The same weights give total 1,160,775 = 67 × 17,325. Mixed and double-heavy blocks have incidence weight 17,325; ordinary blocks have 4,725. Thus ≥67 deletions are necessary.

For either representative, delete all weight-four blocks in the complement containing one remaining heavy point, then insert B. In the first case this is 45 mixed blocks and two double-heavy blocks; in the second case, 66 mixed blocks and one double-heavy block. Every potential five-matching through B must partition the complement, hence meets the deletion star. The original P is already five-matching-free.

## Smaller integer certificate

The two weighted arguments admit integer packet packings: 47 and 67 partitions whose blocks are mutually distinct across partitions in each representative. The explicit 114 packets in LocalStability.lean replace a check over 133,350 partitions. Their verification uses only core Lean's decide, never native_decide, and the generic packet theorem selects a distinct missing block per row. Relabel.lean, Transport.lean and Outside.lean lift them to all 420 outside masks, including the empty set, without any shifting assumption. StabilityBridge.lean uses exactly the parent CertDefs.P and No5, with the existing P_length theorem. Sharpness.lean and Attainment.lean formalize the attaining star and count its possible deletion blocks without scanning 65,536 masks. The final named endpoints are KleitmanE165Cert.outside_cost, extremizer_distance, sharp_ordinary_attained and sharp_heavy_attained.

## Equality classification: written, not yet formalized

In the weighted proof, a minimum deletion set must avoid ordinary blocks and each partition must meet it in exactly one block. For three heavies, fix the singleton heavy in a (2,1,0,0) partition. The mixed-block deletion indicator is the complement of the indicator for the double-heavy block, independent of the ordinary pair (every such pair extends to a partition). A (1,1,1,0) partition forces exactly one of the three constant indicators to be one. For two heavies, (2,0,0,0) forces the double-heavy block to be deleted. For disjoint ordinary pairs X,Y, (1,1,0,0) gives a sum of one for the two mixed-block indicators. For any X,X' choose a common disjoint Y, so the first indicator is constant and the second complementary. Thus the only minimum deletion sets at either weight-three boundary are stars through a remaining heavy point. This classification is a written proof, not a named Lean result yet.

The construction P and exact-value proof retain the attribution in the parent branch, including Chi–Kupavskii–Sokolov–Wang (arXiv:2612.09792). Priority of this local stability sequel is not certified. The standalone Palomar exact-value package and Comparator are in `package/` (exact value only; this stability sequel is not included).

## Replay

Lean 4.36.0, warning-fatal build of CertDefs and all seven new modules, then independent leanchecker replay of each new module. Run audit_stability.py normally and with -O. Negative control: use sharp_ordinary.2.2 to try to prove 48 ≤ 47; kernel decide rejects it. No upstream or Palomar publication is asserted.
