# Deleting a triple on the entire 3s+1 line

**Written proof candidate.** The base cases use the Lean proof in Transition.lean at e98633e. The induction below has not been formalized. No historical priority or uniqueness claim.

Write C(a,k) for a binomial coefficient and L(s) = 18s²−6s+4. For every integer s ≥ 6, a family on n = 3s+1 points without s pairwise disjoint distinct members misses at least L(s) subsets. This is sharp. Requiring at least three points from a fixed set of 3s−1 points prevents such a matching and excludes exactly four copies of each subset of that core of size at most two.

## 1. Delete any present triple

The range 6 ≤ s ≤ 13 is certified in Transition.lean. Suppose s ≥ 14 and the assertion holds for s−1. From a counterexample retain exactly 2^n−L(s)+1 members. Among all such counterexamples maximize the sum of the sizes of the members. This family is upward closed. Replacing any member by a missing proper superset preserves the matching restriction, since a matching using the replacement could use the smaller set instead. Thus the empty set is missing.

Write M = L(s)−1. For **every** present triple T, the family on its complement avoids an (s−1)-matching and the complement has 3(s−1)+1 points. Consequently at most

    M − L(s−1) = 36s−25

missing sets meet T. This bound holds simultaneously for all T in the family.

Call a point active if it occurs in a present triple. Let t be the number of inactive points and r = n−t. If t > 0 then every pair is missing, since it has an extension to a triple meeting the inactive points. All singletons are then missing as well.

If a present four-set leaves only active points, the remaining 3(s−1) points cannot be partitioned into present triples. In a uniform random partition into triples each triple occurs with probability 1/C(3s−4,2), by fixing one point and looking at its partners. There is at least one missing block in every partition. By expectation at least C(3s−4,2) all-active triples are missing.

## 2. Remove forced missing sets

If t ≥ 3, fix three inactive points. Counting all sets of size at most two and all triples meeting these three gives

    1+n+C(n,2)+C(n,3)−C(n−3,3) = L(s)−(n−3).

A fourth inactive point would add C(n−4,2) missing triples, more than the remaining budget n−4. For exactly three inactive points, one of the n−3 four-sets containing all three must be present. The partition argument gives C(3s−4,2) further missing triples, again too many.

For t ≤ 2 remove the following forced sets from the missing family. A copy of an active subset means its union with a particular subset of the inactive points. Keep the remaining sets with their multiplicities when projecting onto the active points. Let B be their number and D the residual upper bound on how many meet any present triple. Put R = r−1. Let E bound the sum of the deficits max(0,3−k) over residual sets avoiding a specified active point, where k counts active points in a set.

* **t = 0.** Remove nothing. B = M, D = 36s−25, E = 3+2R+C(R,2), by counting all possible empty sets, singletons and pairs off the specified point.
* **t = 1.** Remove both copies of every active subset of size at most two. All are missing, including the triples containing the inactive point. B = M−2(1+r+C(r,2)), D = 36s−25−2(3r−3), E = 0. Each copy contributes three singletons and C(r,2)−C(r−3,2) pairs meeting the triple.
* **t = 2.** Remove all four copies of the empty active set and active singletons, and the three copies of each active pair using at most one inactive point. B = C(r,2)−1, D = 36s−25−12−3(3r−6). Since B < C(r,2), some four-set using both inactive points is present. At least C(r−3,2) all-active triples are therefore missing. The residual sets have at least two active points, so E = B−C(r−3,2) suffices.

Every missing all-active triple remains in the residual family in all three regimes.

## 3. Count at a point of maximum degree

Choose an active point v occurring in the maximum number d of residual sets. We have d ≤ D by taking a present triple through v. Among the B−d residual sets avoiding v retain up to three active points from each, retaining all if fewer. Let W be the total number of retained incidences counted with multiplicity. Put A = 2(3B−E). Then

    A−6d ≤ 2W ≤ 2Rd.                                      (1)

On the R other active points join u and w when the triple vuw is present. There are at most d missing edges, because each is a distinct residual triple through v. For a pair count the retained sets meeting it, once each. An edge has count at most D−d by the deletion bound, since the d sets through v already meet vuw. Any pair has count at most 2d by maximality. A set with k ≤ 3 retained points meets kR−k(k+1)/2 ≥ k(R−2) pairs. Thus when 3d ≥ D, summing the counts and using (1) gives

    (R−2)(A−6d) ≤ R(R−1)(D−d) + 2d(3d−D).                 (2)

There are at most 13 isolated vertices. Otherwise at least C(R,2)−C(R−14,2) edges are missing, exceeding D by the calculation below. Each nonisolated vertex has retained degree at most D−d by using one incident edge. Each isolate has degree at most d. When 4d ≥ 3D this gives

    A−6d ≤ 2W ≤ 26d+2(R−13)(D−d).                        (3)

## 4. Numerical contradiction

Let F(z) = (R−2)(A−6z)−R(R−1)(D−z)−2z(3z−D). Define

    H = C(R,2)−C(R−14,2)−D
    P = 3A−2(R+3)D
    Q = 4A−96D−2(R−13)D.

The following table gives coefficients in the basis 1, x, C(x,2), C(x,3) for x = s−14. Each column is a polynomial of degree at most three, so the entries can also be checked by successive forward differences at s = 14,15,16,17.

| t | Quantity | Constant | x | C(x,2) | C(x,3) |
|---|---|---:|---:|---:|---:|
| 0 | R | 42 | 3 | 0 | 0 |
| 0 | D | 479 | 36 | 0 | 0 |
| 0 | A | 18786 | 2826 | 198 | 0 |
| 0 | H | 4 | 6 | 0 | 0 |
| 0 | P | 13248 | 2148 | 162 | 0 |
| 0 | Q | 1378 | 2670 | 360 | 0 |
| 0 | 3F(D/3) | 489684 | 125994 | 19908 | 1458 |
| 0 | 8F(3D/4) | 230469 | 389064 | 104868 | 10368 |
| 1 | R | 41 | 3 | 0 | 0 |
| 1 | D | 233 | 18 | 0 | 0 |
| 1 | A | 9834 | 1512 | 108 | 0 |
| 1 | H | 236 | 24 | 0 | 0 |
| 1 | P | 8998 | 1446 | 108 | 0 |
| 1 | Q | 3920 | 1806 | 216 | 0 |
| 1 | 3F(D/3) | 331816 | 84744 | 13320 | 972 |
| 1 | 8F(3D/4) | 1162501 | 375444 | 70020 | 5832 |
| 2 | R | 40 | 3 | 0 | 0 |
| 2 | D | 116 | 9 | 0 | 0 |
| 2 | A | 4682 | 738 | 54 | 0 |
| 2 | H | 339 | 33 | 0 | 0 |
| 2 | P | 4070 | 690 | 54 | 0 |
| 2 | Q | 1328 | 852 | 108 | 0 |
| 2 | 3F(D/3) | 145380 | 39030 | 6408 | 486 |
| 2 | 8F(3D/4) | 700880 | 206505 | 36378 | 2916 |

In particular H > 0 as used above. By (1) and P > 0 we have d > D/3. If d ≥ 3D/4 then (3) gives A ≤ 32d+2(R−13)(D−d). This right side decreases in d because R > 29. Its value at 3D/4 is less than A by Q > 0. Thus D/3 < d < 3D/4. But F is concave with strictly positive values at both endpoints, contradicting F(d) ≤ 0 from (2).

This completes the written induction. The formalization gap includes the choice of an upward-closed extremal family, relabeling a triple complement, the partition count, the residual projections, both link counts and the symbolic inequalities. No larger finite search is needed by this argument.
