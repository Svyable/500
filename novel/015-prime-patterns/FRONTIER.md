# Rank 391 · What overlaps can buy

Let π(w) count the primes up to w. The question is whether
π(x+w) ≤ π(x)+π(w) for every pair of integers x,w ≥ 2. It remains
open here. Everything below uses a fixed width or finite offset sets.

## The numerical gain

Write D(A,x) for the number of a in A with x+a nonprime, including
0 and 1. A set is admissible if it misses a residue class modulo every
prime. The outer set H lies in [1,130951]. Its 12,464 elements exceed the
prime count 12,239 by 225. A single shift with D(H,x) ≤ 224 would give
at least 12,240 primes in (x,x+130951] and disprove #391. No such
shift is known here.

| Pattern | Width w | Size h | π(w) | Surplus d | d/h |
|---|---:|---:|---:|---:|---:|
| Earlier pattern | 3,159 | 447 | 446 | 1 | 0.224% |
| H | 130,951 | 12,464 | 12,239 | 225 | 1.805% |
| Interior J | 127,573 | 12,173 | 11,944 | 229 | 1.881% |

The strongest rate here is **229/12173**, about 8.409 times 1/447.
The interior pattern J consists of the offsets of H in [3237,130809],
translated down by 3236. A shift giving **11,945 primes** on J is
enough at any x ≥ 2. This compares constructions within this repository.
It gives no global optimality or priority claim.

[verify_interior.py](verify_interior.py) checks every pair of endpoints
from H. Shrinking a nonempty interval to those endpoints preserves its
offsets and can only decrease capacity. The largest surplus fraction
is 229/12173. A prefix dynamic program also computes a maximum disjoint
surplus of 229. Deleting the offsets at which the optimum increases
leaves 12,235 points. The code separately checks every pair of endpoints
among those retained. Thus the exact deletion cost for H is **229**.
The upper bound and the finite maximum ratio use computation.

### Lean statements

* [Interior.loss, many and miss_floor](Interior.lean) give the three
  results below with **229**, **12,173** and **127,573** replacing 225,
  12,464 and 130,951. [Interior.inner_excess](Interior.lean) proves that
  even 228 misses on the outer pattern force an excess at the shorter
  width with start x+3236.
* [Dense.loss](Frontier.lean) gives, for every k, an admissible k-set A
  such that **every** subset satisfying the interval bounds below loses
  at least 225 ⌊k/12464⌋ offsets. No distribution hypothesis enters.
* [Dense.many](Frontier.lean) gives an admissible k-set A and a spacing
  W above any prescribed N and the width w. Write m = ⌊k/12464⌋ and
  E(z,w) = max(0,π(z+w)−π(z)−π(w)). For **every** x ≥ 0,

  $$D(A,x)+\sum_{i=1}^{m} E(x+iW,130951)\ \ge\ 225m.$$

  Each block pays its own deficit in misses or in an actual excess of
  primes at that shift. The blocks are disjoint.
* **Conditional on #391**, each E vanishes. For this construction,
  [Dense.miss_floor and Dense.factor_eight](Frontier.lean) force
  447 D(A,x) > 8k for every x when k ≥ 1,445,824. At k = 1,445,823
  the floor bound alone falls short. This quantifies over a worst-case
  A for each size, with no assertion about a typical set.

## Why combining different windows has a limit

For a nondecreasing natural-valued function c, call B legal if every
half-open interval [l,r) contains at most c(r−l) of its elements.
[Intervals.minmax](Intervals.lean) proves for every finite A that

$$
\min_{B\subseteq A\ \mathrm{legal}} |A\setminus B|
= \max_{\mathcal I\ \mathrm{disjoint}}
\sum_{I\in\mathcal I} \max(0,|A\cap I|-c(|I|)).
$$

Both extrema are attained. Scan the offsets in increasing order.
Keep the next point whenever legal. At a rejection, monotonicity lets
us shorten a violated window to end immediately after the point.
That window was tight before the rejection. Append it to an optimal
certificate from the prefix on its left. Disjointness gives the reverse
inequality for every legal subset.

[Intervals.single_witness and ratio_iff](Intervals.lean) show that if
every legal subset loses strictly more than a given fraction of A, one
window already exceeds that fraction **relative to the offsets inside
it**. Taking the worst case over all admissible sets makes the two
fractional bounds equivalent, since subsets inherit admissibility.
This applies to different widths and patterns simultaneously.

For c(w) = max(1,π(w)), [subadditive_iff](Intervals.lean) identifies
#391 with legality of the actual prime offsets of every admissible set
of positive offsets at every shift x ≥ 2. The step from an arbitrary
legal subset to actual prime values at one common shift remains open.
The tests in [verify_frontier.py](verify_frontier.py) exhaust 1,024
small instances. Without monotonicity, A = {0,1,2} and capacities
c(0),…,c(3) = 0,1,0,3 require three deletions but pack only two.

## Where a near hit could occur

Assume D(H,x) ≤ 224. Call a prime p exceptional if p does not divide
x+62990. The class 62990 modulo p is absent from H for all the small
primes used below. At an exceptional prime the class −x is different.
Its offsets give multiples of p, which are nonprime once x+a > p.

### Lean proof through 97

[Phase.lean](Phase.lean) uses only offsets a > 97 for this step.
Even after this restriction a single exceptional prime through 53
would cost at least 225 misses. The certified costs for the others are

| p | 59 | 61 | 67 | 71 | 73 | 79 | 83 | 89 | 97 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Cost at least | 207 | 196 | 173 | 168 | 162 | 148 | 139 | 130 | 120 |

Two different primes p,q can share at most ⌊130951/(pq)⌋+1 offsets
by the Chinese remainder theorem. Subtracting this overlap still leaves
at least 234 misses in the finite check. Lean proves the strict bound
above 224 needed for [unique_exception](Phase.lean). If P is the
product of primes through 97, then P divides p(x+62990) for some p ≤ 97.
Thus [Dense.near_bound](Frontier.lean) gives

$$x+62990\ge P/97=23768741896345550770650537601358310.$$

### Written extension with integer checks through 599

[Incidence.moment](Incidence.lean) proves the general counting
inequality in Lean, including the diagonal in its double sum. The
applications to 599, the finite minima and the two numerical cutoffs
use [incidence.py](incidence.py) and are outside the Lean audit. In particular the preceding bound ensures x > 599,
so all offsets may now be counted. Fix a set S of n exceptional primes
from 59 through 599. Let Fₚ consist of the offsets a with p dividing x+a.
All these sets lie inside the same 224 misses. If an offset belongs to j
sets, its contribution to twice the total sizes less the pairwise
overlaps is 2j−j(j−1)/2 ≤ 3, since (j−2)(j−3) ≥ 0 for integral j. Hence

$$2\sum_{p\in S}|F_p|-\sum_{p<q\in S}|F_p\cap F_q|\le 3\cdot224.$$

**First bound.** Let cₚ be the minimum size of any class other than
62990 modulo p. There are 83 primes in this range with cₚ ≥ 16.
All offsets are odd, so two common offsets differ by a multiple of
2pq. If 25 of these primes were exceptional, the 300 pairs would
have weights

$$2(c_p+c_q)-24(1+\lfloor65475/(pq)\rfloor).$$

Their sum cannot exceed 24·3·224 = 16,128 by the inequality above.
Even the 300 smallest weights among all 3,403 pairs sum to 16,178.
Thus at least 59 of these primes, plus the first 16, divide x+62990.
The product of the first 75 primes minus 62990 exceeds 10¹⁵³.

**Stronger bound.** Now allow 228 misses. For each of the first 15
primes through 47 the code checks more than 228 offsets above 97
in every class except the center. These primes divide x+62990, so
x > 599. Use all 94 primes from 53 through 599. Suppose 30 are
exceptional. Fix p and a candidate failed class C modulo p, excluding
the absent class. For each q ≠ p let E run over its classes other than
the absent class. Compute a lower bound for

$$b_q(C)=\min_E\{2|E|-29|C\cap E|\}.$$

A disjoint E costs at least 2c_q. For classes meeting C, the code visits
each element of C and increments its class count modulo q. The last
visit to each class gives its exact cost. Take the lower of the
disjoint bound and all these costs. For fixed C add the 29 smallest
partner bounds to 58|C|, then minimize over C. This is a lower bound
for p's contribution with its actual failed class held fixed.

Summing the 30 smallest such contributions gives **39,778**. For the
actual 30 classes, summing over ordered pairs counts the size terms
116 times and each unordered intersection with coefficient −58.
The same inequality bounds this by 58·3·228 = **39,672**.
Consequently at most 29 of the 94 primes are exceptional.
At least 15+94−29 = 80 distinct primes divide x+62990. Multiplying
the first 80 primes and subtracting 62990 gives **x > 10¹⁶⁶**.

**Interior pattern.** Repeat the argument on J with center 59754.
Again all primes through 47 are forced. The 92 primes from 53 through
587 give an ordered sum of **39,870**, above **39,672**. Therefore at
least 15+92−29 = 78 distinct primes divide x+59754. The first 78 primes
already have product greater than 10¹⁶¹+59754. Thus any shift hitting
11,945 offsets of J has **x > 10¹⁶¹**.

The cutoffs concern these particular patterns. They do not exclude
other counterexamples to #391, including windows with many primes
outside the patterns.

## Reproduction and provenance

The larger pattern was found by a local search on 131,072 positions.
Start by omitting classes through a common center for small primes,
then repeatedly choose an omitted residue that removes the fewest
currently available offsets. Shuffle the prime order, vary the center,
and trim both ends to maximize the fractional surplus. The search is
dispensable for verification.

* [sieve.txt](sieve.txt) lists 331 pairs p,r. Strike positions congruent
  to r modulo p from 1 through 130951 to recover H exactly.
* [Bitmap.lean](Bitmap.lean) proves the bit counts, progression masks,
  admissibility test and prime-count upper bound used in
  [Dense.lean](Dense.lean). A column supported on multiples of q can
  be counted from below by reducing its bitset modulo 2^q−1 because
  each set bit contributes 1 modulo that number.
* Run `bash check.sh` in this directory. Python compares the bitset,
  omitted residues, factor witnesses and the prime count independently.
  Lean checks both cardinality and admissibility and proves the upper
  bound on π needed for the implication. The exact prime count and
  the stronger incidence bounds are reproducible with
  `python3 verify_frontier.py`, `python3 verify_interior.py` and
  `python3 incidence.py`.
