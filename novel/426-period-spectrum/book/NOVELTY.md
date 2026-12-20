# Prior work and scope · 20 December 2026

**Claim assessed.** Six ordinary integer tiles of size 3990, all of whose proper subfamilies have a common complement with period group exactly 15924090ℤ, with no such complement for all six. The test bound ω(m) comes from this project's single-shift model. We have not located an external conjecture proposing it for arbitrary tiles.

**Assessment.** The specific grid obstruction appears original to this project within the sources checked. Its first source here is [the earlier Lean proof](https://github.com/Svyable/500/pull/169). The two-page argument and isolated Lean package present that same result. No claim of first publication, smallest size, sharpness of six or independent peer review is made.

## What is already known

- [Łaba and Londner, Theorem 2.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/combinatorial-and-harmonicanalytic-methods-for-integer-tilings/21F92E36210451C3039EA5CC6D1883E8) discusses Sands's divisor exclusion. [Greenfeld's survey slides](https://pdf.pirsa.org/files/23020021.pdf) give the classical coprime dilation lemma. Even the [Frobenius group-algebra proof in Lean](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/IntegerTilings/CyclicDivisorExclusion.html) has precedent. We claim none of these ingredients.
- [Łaba and Zakharov](https://doi.org/10.1112/blms.70023) study how small a period an individual tile admits. [Hu et al.](https://arxiv.org/abs/2612.27859) study testing and least attainable periods. Here even the full family admits the lattice complement 3990ℤ. What fails is a different, prescribed least period.
- [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849) classify fundamental periods and tiling families for prime-power cardinalities. Our size has five different prime factors.
- [Positive-definite weak tilings in cyclic groups, §3](https://arxiv.org/abs/2612.15147) obtains common complements under hypotheses on positive-definite tilings in two-prime groups. A common complement need not have trivial translation stabilizer.
- [Jitendra Prajapati's T2 work](https://arxiv.org/abs/2609.22280) concerns cyclotomic conditions on individual tiles. Prajapati deserves credit for that proof and its original [Lean formalization](https://github.com/infinityscroll/coven-meyerowitz-t2). The six-tile result neither proves nor refutes T2 and does not depend on it.

## Search limits

Web and arXiv searches used “common tiling complements”, “simultaneous tilings”, “Helly”, “3990 3991”, “prescribed fundamental periods”, “divisor exclusion” and “aperiodic factorizations”. We looked for both the exact example and more general results that would imply it. Different terminology, nonindexed material and unpublished results may escape this check. An earlier construction forcing a trivial stabilizer for each deletion but a nontrivial one for the full family would be particularly relevant.
