# Matching the two largest parts

Let T be a tree with a unique centroid. Let S consist of all smaller
component sizes in the one-edge deck, including 1. List all **distinct**
triples a < b < c in S with a+b+c = n, the number of vertices.
Keep only the pair {b,c} from each triple.

**Theorem.** If the kept pairs are pairwise disjoint, then the complete
one- and two-edge decks determine all strict nesting counts in T.
There is no bound on branch order or the number of triples.
With the additional repeated-star condition from [the reconstruction
argument](README.md), these decks determine the tree up to isomorphism.

## Proof

Use the difference d of the nesting tables of two trees with the same
decks. Both have the same S. The [slot count](SINGLETON.md) gives the
Kernel equations including zero column sums. A triple is live if some
pair in it has nonzero difference. An absent size makes both incident
entries zero, so the rim equation forces the third to vanish as well.
Thus every live triple belongs to the list.

Suppose all live middle sizes are at most B. For each nonzero entry
d(i,j) with j > B, **j must be the largest part of a live triple and i
one of the other two parts**. To see this, descend on j. If 2(i+j) ≥ n,
the rim equation on i,j,n−i−j gives the conclusion directly. A tie
forces zero and a part above the branch bound also forces zero.
Otherwise use

    d(i,j) = d(i,i+j) + d(j,i+j).

A nonzero summand would, by descent, give a live triple p < q < i+j,
with p+q > i+j and q ≤ B < j. Hence p > i and q < j. Neither i nor j
can occur among p,q, a contradiction.

Choose a live triple a < b < c with b maximal, taking B=b.
Only d(a,c) and d(b,c) can occur in column c, by the observation and
the matching hypothesis. Their sum is zero, so the rim equation gives
d(a,b)=0.

In column b, a nonzero rim entry would have to come from the same
triple and hence equal d(a,b). A nonzero split entry d(i,b) requires
a live triple ending at i+b with middle size at most b. Its two smaller
parts sum to more than i+b, so the smaller exceeds i. The contributing
part must be b, necessarily the middle. Matching now gives i+b=c.
Column b therefore has at most one nonzero entry, which its zero sum
rules out. Finally 0 < c−b < a, so

    0 = d(c−b,b) = d(c−b,c) + d(b,c) = d(b,c).

This contradicts liveness. Without live triples take B=0 in the initial
observation to finish.

## Arbitrarily many triples

For k ≥ 1 set L = 10^k and n = 3L. Take sizes

    L−2·10^i,  L−10^i,  L+3·10^i     (0 ≤ i < k).

Realize them in increasing order by starting with a star rooted at its
center and adding a parent plus enough leaves at each new parent to
reach the next size. Attach the largest to a new centroid and fill
the remaining places with leaves there. All branches are strictly
smaller than n/2. The only additional size is 1, which cannot enter
a triple since 1+2(1.3L) < 3L. A zero sum of three offsets requires
all three at one exponent. Indeed the least occupied decimal place
must sum to zero modulo ten, and a proper nonempty subset of the
three available coefficients −2,−1,3 cannot do so. Hence precisely
the k indicated triples occur. Only leaves repeat, so reconstruction
also applies.

The chain is optional. Any fixed rooted tree can be attached as a second
branch once L is ten times its size or larger. No new triple occurs
because 1.3L + 1.3L + 0.1L < 3L. Thus the nesting conclusion allows
arbitrary rooted subtrees. To retain reconstruction, one can first pad
the extra tree bottom-up with leaves so its nonleaf orders are distinct,
then choose k large enough. In particular the examples need not be
caterpillars.

## Formal scope

Matching.lean proves the algebraic theorem Fringe.recoverMatching from
Kernel, the strict size bound and Matching on live triples. The corollary
Fringe.recoverSpectrum derives this assumption from the support condition
and the matching test on S. The reduction
from trees, the explicit family and the reconstruction corollary above
are mathematical arguments outside that theorem. No priority claim is
made. This is a sufficient condition, leaving Stanley's general question
open.

    lean -o Base.olean Base.lean
    LEAN_PATH=. lean Matching.lean
