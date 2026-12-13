# Three exact lines of the Erdős–Kleitman problem

Research draft, 13 December 2026. Written proof with finite integer certificates. See README.md for the scope of Lean verification and priority. The finite method builds on [Svyable/500 #44](https://github.com/Svyable/500/pull/44). Compare [Chi–Wang](https://arxiv.org/abs/2605.06389) and the [large matching theorem](https://arxiv.org/abs/2612.09792). Those asymptotic results are not used.

Let e(n,s) be the largest size of a family of subsets of [n] containing no s distinct pairwise disjoint members. Put n = 4s − ℓ and B(x) = binom(x,3).

**Claim.** For ℓ = 2, 3, 4 and s ≥ max(4,ℓ+1), and also for ℓ = 5 and s = 7,8,

    e(n,s) = 2^n − 1 − n − binom(n,2) + binom(ℓ−1,2) − B(n−ℓ+1).

The only maximizers are P(L) = {A : |A| + |A ∩ L| ≥ 4}, with |L| = ℓ−1.

Indeed these families contain all sets of size at least four, the triples meeting L and the pairs inside L. The total weight of the ground set is 4s−1, proving feasibility. We can exclude the empty set throughout. Replace it by an absent singleton (one must exist). Any new matching would work with the empty set instead. The resulting classification excludes singletons and so also rules out equality before replacement.

## Finite proof

Run **python3 -O check.py** in this directory. The standard-library checker covers ℓ = 2,3 for s = 4 through 8, ℓ = 4 for s = 5 through 9, plus the two ℓ = 5 cases. Three redundant checks cover ℓ = 3 for s = 9,10,11 independently of the transition proof. These 20 certificates have zero excess. The optional search script generate.py takes s and ℓ as arguments and uses SciPy and NumPy. Search is unnecessary for replay.

Apply ordinary left shifts i < j, replacing j by i only when i is absent and the replacement is missing. These preserve size and cannot create a matching. Indeed a new matching uses one changed set containing i. Restore its old version unless another matching set contains j. In that case the other set survived with j, so its i-version was originally present and the two changes can be reversed together. Iteration terminates by decreasing the sum of labels. Consequently every componentwise smaller set of the same size as a member is present.

Write x_A for membership of nonempty A of size at most four. Each row in proofN.json ends in its right side and positive integer multiplier. The preceding terms are set and coefficient pairs. The checker validates either a componentwise comparison x_A − x_B ≤ 0 or

    x_A1 + … + x_Ad ≤ d−1.

For the latter row each template A_i has a positive multiplicity r_i, summing to s. Process all coordinates of all templates in increasing order. At each coordinate of template i allocate the next r_i unused labels, one to each of its copies. The checker infers r_i from the first coordinate and verifies every batch ends exactly at its coordinate. This constructs s disjoint nonempty sets each dominated by its template. Presence of all templates would give a forbidden matching. This permits several different templates to repeat simultaneously.

For each column the checker adds the least nonnegative multiple of x_A ≤ 1 needed to reach D on P and D + D/1000 off P, for the positive scale D in the file. All variables are nonnegative. The resulting right side equals D times the number of small sets in P. Thus even after adding the trivial bounds on larger sets,

    |F| + |F outside P| / 1000 ≤ |P|

for shifted families with L = [ℓ−1]. Equality in cardinality forces F = P.

### Reversing a shift

If a shift gives P, the only ambiguous case has i special and j ordinary (the opposite orientation cannot be a shifted output, by testing a triple with two other ordinary points). For each set R avoiding i,j of weight exactly two there is a choice between R+i and R+j. All other memberships are fixed by the two-element shift orbits. Each R is an ordinary pair or one remaining special point.

Two disjoint R of opposite choices give two disjoint sets of weight four if we temporarily count **both** i and j as special. Complete them by giving every unused special point two fresh ordinary points and partitioning the rest into fours. This works because the temporary weight is 4s and there are ℓ ≤ s special points, each needing at most two ordinary points. All completing sets avoid i,j and were fixed. This contradicts feasibility. The disjointness graph on the R is connected since any two have a common disjoint ordinary pair (there are n−ℓ−1 ≥ 6 ordinary points outside i,j). Hence the choice is constant and the original family is also of the claimed form.

## Uniform proof for the remaining s

Use ℓ = 2,3 with s ≥ 9, or ℓ = 4 with s ≥ 10. Write G for the triples, t for their matching number, p for the number of pairs plus singletons, and M for the number of missing fours. We work directly without shifting. By [Frankl's three-uniform matching theorem](https://arxiv.org/abs/1205.6847), for matching number at most a ≤ s−1 the triple count is at most

    U(a) = max(B(3a+2), B(n)−B(n−a)).

For a = s−1 and a = ℓ−1 the second branch dominates. Write T = B(n)−B(n−ℓ+1). It suffices to bound |G| + p − M by T + binom(ℓ−1,2).

Give a small set of size k ≤ 3 saving 4−k. A witness is a disjoint collection with total saving at least ℓ. If it has b < s members, there remain at least 4(s−b) points. Partition a fixed subset of that size uniformly into fours. At least one block must be absent, so by expectation

    M ≥ binom(4(s−b),4)/(s−b) = B(4(s−b)−1).

### Witness with small members available

Suppose a witness exists and p > 0. We may take at most ℓ−1 members. Indeed truncate at the first crossing after ordering by decreasing saving. If only triples were used, replace the triples meeting any available pair or singleton by that set, retaining just enough other triples. It hits at most its size in triples and saves at least that much.

For ℓ = 2,3, use p ≤ binom(n+1,2) and M ≥ B(n−3ℓ+3). For ℓ = 4, if there are two disjoint members of size at most two use b = 2 and the same trivial p bound. Otherwise p ≤ n, since intersecting pairs form a star or a triangle and at most one singleton is possible. Use b ≤ 3. In each case U(s−1) + p − M < T by the arithmetic below.

### Witness consisting of triples, p = 0

Here t ≥ ℓ and M ≥ B(n−3ℓ−1). This gives |G| − M < T for s ≥ 9,12,15 respectively. For the intervening cases take h = 9 except h = 12 at (ℓ,s) = (4,14). If t < ℓ+h/3 then U(ℓ+h/3−1) − B(n−3ℓ−1) < T.

Otherwise choose two unions X,Y of ℓ triples each from one matching, differing by h/3 triples on each side. The first count already charges B(n−3ℓ−1) missing fours avoiding X. Now partition the complement of Y into r = s−ℓ fours, each meeting X. Put H = X outside Y, of size h. Write h = ur+v with 0 ≤ v < r. Use r−v blocks containing u points of H and v blocks containing u+1, uniformly random within these restrictions. Here 1 ≤ u ≤ 3. At least one block is absent. A given four with j points of H occurs with probability w_j / (binom(h,j) binom(4r−h,4−j)), where w_u = r−v and w_(u+1) = v. Thus the **additional**, disjoint count of missing fours is at least

    min over w_j > 0 of binom(h,j) binom(4r−h,4−j) / w_j.

This gives strict inequality in all eight transition cases.

### No witness

We have |G| ≤ T. For ℓ = 2 there are no pairs or singletons and equality is the intersecting star by Erdős–Ko–Rado. For ℓ = 3 there are no singletons. If a pair exists every triple hits it. A second pair forces the loss of at least binom(n−4,2) triples hitting the first but missing the second (fix a point of the first outside the second). This exceeds the possible gain since the pairs intersect and number at most n−1. Thus equality needs one pair and every triple hitting it.

For ℓ = 4 a singleton forces all other small sets to meet it, giving at most binom(n−1,2)+n < T. Otherwise pairs intersect. Fewer than three cannot give equality. Fix a pair ab. The triples avoiding it intersect one another and so number at most binom(n−3,2) by Erdős–Ko–Rado. Together with all triples hitting ab this gives precisely the ceiling T.

If at least three pairs form a star with center a and leaves b,c,d, any triple avoiding ab and missing c forces a loss of at least binom(n−6,2) triples of the form bxy, by taking x,y outside that triple and a,b,c. Otherwise the pair ac and the two triples would form a witness. This loss exceeds the possible pair gain. The same applies to d. If neither loss occurs all triples avoiding ab contain both c and d, leaving at most n−4 such triples, again too few. The only remaining case is the triangle ab,ac,bc. Equality requires every triple hitting ab, and every triple avoiding ab must contain c by the same loss argument. This is exactly P on the triangle. In every equality case all sets of size at least four are forced by cardinality.

### Arithmetic audit

Run **python3 tail.py**. For each ℓ it checks the branch comparisons and the strict margins T + lower bound on M − upper bound on |G| − upper bound on p. On the infinite tails each tested expression is a polynomial of degree at most three in s. The printed forward differences at the start are nonnegative with positive constant, proving positivity by the Newton binomial expansion. For the eight transition cases it evaluates both matching-number branches directly, rounding the extra lower bound down. The smallest margins in those two branches are 375 and 500 respectively.

## A change of extremal construction at (19,6)

**Additional claim.** e(19,6) = 523672. No uniqueness claim here.

Take all sets with at least three elements in a fixed 17-point core. Six disjoint members would require 18 core points. Exactly 4(1 + 17 + binom(17,2)) = 616 sets are excluded. This beats the ℓ = 5 formula above by 24 sets. All sets of size at least five are present.

The 21st certificate, proof19.json, uses the same shift and repeated-template rows. The checker uses the ordinary objective without an outsider penalty in this one case. Its exact upper bound on nonempty sets of size at most four is 4420, matching 680 triples inside the core and 3876 − 136 = 3740 fours meeting the core at least three times. The empty-set replacement still proves the upper bound. This case and the two other ℓ = 5 values show why the choice of construction matters.
