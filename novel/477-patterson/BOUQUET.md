# When the root obstruction disappears in pairs

Let B(m) be the spider with one leg of length three and m−3 legs of
length one. Write X–R–Y–Z for the long leg, with X the center and
R the distinguished root. Assume m ≥ 5.

* R can carry zero in a graceful labeling of B(m) exactly when
  3 divides m or 4 divides m.
* For every even m ≥ 6 and every k ≥ 1, take 2k disjoint copies of B(m).
  Add a new hub and join it by one edge to each R. This tree has a
  graceful labeling with zero at the new hub.
* Consequently m = 12r+10 gives an infinite family for which every
  branch fails the individual root test. The same holds for m = 12r+14.

The prescribed vertex changes from R to the new hub. No claim of
zero-rotatability at every vertex is made.

## The single branch

With R labeled zero, let x,y,z label X,Y,Z. The neighbors of X take
every label from 0 to m except x,y,z. The other weights are y and
|y−z|. This is precisely the spectrum predicate Rooted in Branch.lean.
Covering 1 through m implies distinctness because there are m edges.

Weight m forces x or y to equal m. If y=m, weight m−1 forces x=m−1
or z=1. In the second case weight m−2 forces x≥m−2. In either case
x−z is positive and missing. Thus x=m. The two missing weights
m−y and m−z must be y and |y−z| in some order. Solving gives
(y,z)=(m/2,3m/4) or (2m/3,m/3), both sufficient.

## The paired construction

Put m=2h and n=m+1. Label the new hub 0 and split the remaining
labels into 2k successive blocks of n labels. Pair block i with
block 2k−1−i using indices starting at 0. Write L and H for the lower
and higher block. Residue a in block j denotes 1+jn+a.
Connect each block's final label to the hub. This accounts for every
positive multiple of n up to 2kn.

In each pair, distribute the vertices as follows.

| Copy | X | R | Y | Z | Other leaves |
|---|---|---|---|---|---|
| A | L(0) | H(2h) | L(h) | H(1) | H(a), a outside {0,1,h,2h} |
| B | H(0) | L(2h) | H(h) | L(h−1) | L(a), a outside {0,h−1,h,2h} |

The table partitions both blocks. For an internal edge L(a)–H(b),
the weight is (2k−1−2i)n + b−a. Copy A supplies all positive offsets
1 through 2h except 1, and also −(h−1). Copy B supplies all negative
offsets except −(h−1), and also 1. Together they fill every nonzero
offset of absolute value below n. The intervals about consecutive odd
multiples of n are disjoint and leave just the multiples already used
by the hub. This proves gracefulness.

Mirror.lean proves the exact signed-offset criterion for arbitrary
edge tables. Bouquet.lean defines the edges by offset and proves
the criterion for twins, then combines the results in rescue. The
identification of that edge table with the named branches is given
above and tested separately by test_bouquet.py. The formalization uses
integer vertex labels and edge tables, without a SimpleGraph isomorphism.

## Context

The construction is related to the extended garland and substitution
constructions of [Mavronicolas and Michael](https://www.sciencedirect.com/science/article/pii/S0012365X08005992).
The paired proof uses complementary signed differences across two copies.
The local classification is a diameter-four question, so compare
[Van Bussel](https://doi.org/10.1016/S0012-365X(03)00152-3) before
making any priority claim.

## Exact limits of the paired construction

For m ≥ 5 and k ≥ 1, the mirrored construction with 2k copies works
exactly when m = 5, 2 divides m, or 3 divides m. Pairing succeeds
despite failure of the individual root test exactly at **5** and
**m congruent to 2 or 10 modulo 12**.

The precise model in [TransportSpectrum.lean](TransportSpectrum.lean)
fixes both roots in the final slots, uses opposite bipartition classes
in each block, and repeats one edge table across the k pairs.
The first block contains center A, elbow A and tip B in slots a,u,t.
The second has center B, elbow B and tip A in slots b,w,v. All other
non-root slots hold leaves of the opposite center. The predicate
`Exact` requires both inclusions between these edges and the table.
The theorem concerns this labeling scheme. It gives no obstruction
to other graceful labelings of the tree.

Here is the rigidity argument behind [Spectrum.lean](Spectrum.lean).
The two extreme offsets force a or u to vanish and b or w to vanish.
Suppose a is positive, so u is zero.

* If b is zero, the offsets m−1 and m−2 force a ≤ 2. Avoiding a
  zero edge forces a to equal v or w. The missing negative offsets
  −a and −t require a = m−w or a+w = t, and t = m−w or t < a.
  Checking the missing positive offset from a to the other occupied
  slot leaves no solution for m ≥ 6.
* Otherwise w vanishes. The offsets ±(m−1) imply a = 1 or v = m−1,
  and b = 1 or t = m−1. If a and b differ, avoiding zero forces
  a = v and b = t, and the offset b−a cannot be supplied under
  these conditions. If a = b, the hole v−a rules out a = 1.
  Then v = t = m−1, and the offsets m−2 and v−a are incompatible.

Exchange the blocks to get a = b = 0. The two stars leave holes
+w, +v, −u, −t. The four remaining edges have offsets m−u, v−u,
w−m, w−t. Matching gives exactly two rows, with distinct positive
slots in each block.

* u = w = m/2 and t+v = u.
* u = w = m/3 and t = v = 2u.

At m = 5 take (a,u,t) = (0,2,1) and (b,w,v) = (1,0,3).
The proof constructs a table by selecting one edge per signed offset
and proving uniqueness. Conversely, injectivity fills the signed range
by finite cardinality. The existing mirror criterion then applies.
The endpoints are `Patterson.Mirror.classification` and
`Patterson.Mirror.rescueIff`. No priority claim is made.
