# Kleitman e(21,5) and uniqueness

Lean 4.36.0, core only. Run `bash verify.sh` with lean and leanchecker on PATH. This creates a clean scratch project from source, checks the combinatorial witnesses, builds the 48 blocks, replays every module with leanchecker, and audits the three final declarations.

* `K21.e21_5` proves the upper bound for all duplicate-free families of 21-bit masks without five distinct pairwise disjoint members, and exhibits a family attaining it.
* `K21.shifted_bound` proves the equality characterization after compression and removal of the empty set.
* `K21.e21_5_unique` proves that every extremal family has the stated form for some three marked points. The reversal argument in Geometry, Reverse and Unique covers all shifts and the initial empty-set replacement.

The compression, weight and counting routines in Base are adapted from the e(16,5) proof in this repository. The obstruction packing uses a different certificate. Python generates explicit shift paths and a lookup function assigning each trigger a row number. The kernel checks every path and label. Collisions outside the checked triggers cannot improve the upper bound. The proof takes one absent mask per row and uses the labels to prove injectivity. At equality every absent mask must be among those chosen. The four short contradictions in Trace complete the shifted case. The programs that find the certificates are outside the trusted proof. No novelty or priority claim.


Here e(n,5) is the largest size of a family of subsets of [n] without five distinct pairwise disjoint members. The certificates use only integers. The two verification programs need Python 3.10+ and no third-party packages. The Python checks are independent of Lean.

## Lower bound

Write n = 5m+1. Give points 1,2,3 weight two and all others weight one. Take all sets of weight at least m+1 (the Chi–Wang candidate P described in Svyable/500). Five disjoint members would weigh at least 5m+5, exceeding 5m+4. The omitted count is

    D = sum_{j=0}^3 C(3,j) sum_{k=0}^{m-2j} C(n-3,k).

Empty sums vanish.

## Reduction to shifted families

If the empty set belongs, some singleton must be missing since n ≥ 5. Replace the empty set by this singleton. A new matching would give an old one by replacing the singleton with the empty set.

For i < j, simultaneously move each set containing j but not i to its i-for-j replacement if the replacement was absent. This preserves size and nonemptiness. In a new five-matching at most one member is new, since each moved set now contains i. Restore that member. If j conflicts with another member B, then B survived the shift despite containing j and avoiding i. Hence its i-for-j replacement belonged to the old family. Use that replacement to restore disjointness. This contradicts the original prohibition. Iterate until stable, as the total sum of indices decreases on every effective step. The resulting family contains every coordinatewise smaller set of the same size as each member, by decreasing sorted coordinates in order from the smallest.

## Upper bound by disjoint rows

Bit zero denotes point 1. A line x c y1 ... y(5-c) lists five triggers, with x repeated c times. All are nonempty. For every occurrence of every bit, take its point index as a deadline. If the sorted deadlines satisfy d_i ≥ i, assign point i to the occurrence with deadline d_i. This gives five disjoint nonempty sets, each coordinatewise at most its trigger. If all triggers were present, shiftedness would give a forbidden matching. Thus each row costs at least one omitted set, even when triggers repeat within the row.

No trigger appears in two rows. The empty set contributes one further omission. Each x lies outside P and all other triggers lie in P. Thus covering all nonempty outsiders proves the upper bound 2^n − D. For an incomplete packing of R rows the upper bound is 2^n − 1 − R.

The first checker enumerates outsiders and sorts deadlines. The second independently uses the binomial count and explicitly allocates the latest free point under each deadline. It checks coordinatewise domination. Both reject on failure, even with Python optimization enabled.

## Replay at n = 21

    python3 -O check.py 4 21.txt --exact
    python3 -O replay.py 4 21.txt

4,566 rows use 10,896 distinct nonempty triggers. Including the empty set, 4,567 omissions yield e(21,5) = 2,092,585.

## Equality and uniqueness at 21

    python3 -O unique.py

In equality every row omits exactly one distinct trigger and all nonempty masks outside the rows are present. The equality checker uses Boolean propagation. A present set forces each adjacent left shift present. An absent set forces each adjacent right shift absent. In particular any trigger with a right neighbor outside the packing is present. An absent trigger forces the other distinct triggers of its row present. When all but one are present, the last is absent. A conflicting assignment or an entirely present row is impossible.

For each cardinality 1 through 4 the smallest possible outsider under coordinatewise order is respectively {1}, {1,2}, {1,4,5}, {4,5,6,7}. These are masks 1, 3, 25, 120. The checker derives a contradiction from each membership assumption. All larger sets belong to P. Thus an extremal shifted family is contained in P, and equality of sizes gives P.

To undo a single shift suppose its output is P for some three heavy points. In each two-element orbit under exchanging i and j the shift preserves the number present. If their weights are equal all orbits are fixed. The output cannot have j heavy and i light since an orbit formed with three other ordinary points would be oriented the wrong way. For i heavy and j light, the only ambiguous orbits are the pairs A+i, A+j where A avoids both points and has weight three. Exactly one was present before shifting.

Two disjoint such bases A and B must have the same orientation. Otherwise their chosen extensions are disjoint and leave weight 24 − 3 − 3 − 2 − 1 = 15. The remaining at most two heavy points can be placed in separate blocks, then ordinary points fill three blocks to weight five each. All three blocks avoid i,j and therefore belonged to the input too, a forbidden matching. The graph joining disjoint bases is connected as any two bases miss a common triple among the 17 ordinary points outside i,j. Thus every orientation agrees. The input is P or its transposition. The checker also tests all 143,072 disjoint pairs of the 714 bases.

Induct backwards through all shifts. A preliminary empty-set replacement would have introduced a singleton, impossible in any copy of P. This proves uniqueness up to relabeling for the original family.

