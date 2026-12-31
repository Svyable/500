# Dec. 23, 2026: exact cuts and corrections to the scout packets

Scope: **research notes, written proofs and exact integer checks; not Lean
certification, not Palomar, not an external priority claim.** This preserves
two independent pieces of work without altering the live Kleitman proof
stack (#385, #416, #411, #415, and draft #456).

## 1. Positive order-three simultaneous unimodularity

The target is (Ain\mathbb Z^{3\times3}), all entries at least 2, with
`det A = det A^[3] = 1`, where the exponent applies entrywise.
[Choudhry (2021)](https://arxiv.org/abs/2110.12643) constructs solutions
with a zero entry and leaves the no-zero, no-unit version unresolved.
[Li–Wang–Ye–Zaharescu (2026)](https://arxiv.org/abs/2610.14546) establish
positive solutions for every order at least 10. Neither source provides
the positive order-three witness sought here. The supplied scout packet
reports exhaustive failure in the entry box [2,30]^9 and several larger
ansatz searches; those runs were not independently replayed here.

### Exact diagonal-product reduction

For
```
A = [ a b c ; d e f ; g h i ]
X = (aei, bfg, cdh)
Y = (ceg, bdi, afh).
```
Both required determinant equations are exactly
`sum X - sum Y = 1` and `sum X^3 - sum Y^3 = 1`. Also
`prod X = prod Y` since each product multiplies all nine entries once.

Put S=sum Y, u=e2(X), v=e2(Y) and P=prod X=prod Y. Newton's
identity for the sum of cubes gives

```
(S+1)u - S v = S(S+1).
```

As gcd(S,S+1)=1, this is equivalent to
`u=kS`, `v=(k-1)(S+1)` for some integer k.
Consequently the even and odd diagonal products are roots of the two
monic cubics

```
fX(t)=t³-(S+1)t²+kSt-P,
fY(t)=t³-St²+(k-1)(S+1)t-P.
```

Conversely these equations and equal products imply both determinant
identities once the diagonal products are realized by an actual matrix.

**Finite search without bounding the largest product.** Sort X=(x,y,z),
8<=x<=y<=z. Since S=x+y+z-1,

```
e2(X) = (x+y)S - ((x+y)(x+y-1)-xy).
```

Thus S divides the positive integer D=(x+y)(x+y-1)-xy. Fixing
(x,y), enumerate all positive divisors S of D and set z=S-x-y+1,
keeping z>=y. This is exhaustive for that pair even when z has no imposed
upper bound. Compute k=e2(X)/S. For a candidate odd triple, the smallest
root d must divide P, satisfy 8<=d<=S/3, and leave the other two roots
with sum S-d and product P/d. Check
`d(S-d)+P/d=(k-1)(S+1)` and use an exact perfect-square discriminant
test to recover those roots.

**Factor-allocation test.** Each even permutation and each odd permutation
share exactly one entry; all nine intersections are distinct. Form the
3x3 grid g indexed by even/odd permutations. A grid of positive integers
with row products X_i, column products Y_j and every g_ij>=2
is equivalent to a positive matrix with these ordered diagonal
products: permute its nine entries by the intersection correspondence.
For each prime dividing P, enumerate all nonnegative integral 3x3
exponent tables with the three row valuations of X and the three column
valuations of Y as margins. Multiply tables across primes and retain
only grids with every entry >=2. This is a finite, exhaustive
factor-allocation test. The quick pairwise gcd>=2 test alone is
necessary but not asserted sufficient.

### New bounded receipt

Run `node cube_diagonal.mjs`. Independent BigInt computation in V8:
8<=x<=y<=250, with no explicit bound on z.

| Quantity | Count |
|---|---:|
| (x,y) pairs | 29,646 |
| x,y,z passing divisor gate | 195,306 |
| abstract odd triples satisfying both sums and equal product | 0 |
| admissible grids | 0 |

The checker has determinant-only negative, exact root-recovery and
factor-grid positive/negative controls. The zero count does **not**
settle the positive order-three case: the second-smallest even product
may exceed 250. It is not another [2,250]^9 box claim.

## 2. Kleitman e(31,5): a stronger method falsifier

The scout packet proposed adding Kruskal–Katona upper-shadow bounds to
the partition-density inequalities. The quoted colex upper-shadow
chords were not valid for present layer densities. The minimum upper
shadow is obtained by a lex initial segment (equivalently by taking
complements of a colex initial segment and applying the lower-shadow
theorem). Applying colex directly to the original j-sets is not a
minimum upper-shadow calculation.

**Explicit counterexample to the proposed density-only strategy.** On
[31], use the lexicographically first q_j members on each j-layer,
where

```
q_0,...,q_3=0
q_4=floor(C(31,4)/4)=7866
q_5=floor(C(31,5)/2)=84955
q_6=floor(3 C(31,6)/4)=552210
q_j=C(31,j) for j>=7.
```

This is a shifted upset. Lex initial segments are shifted, and their
upper shadows are lex initial segments: a (j+1)-set belongs to the
upper shadow iff its lex-smallest j-subset belongs to the segment.
The actual upper-shadow sizes at j=4,5 are 52,905 and 427,727,
respectively, so both fit inside the next chosen segment. The higher
layers are full. The checker obtains these counts in two independent
ways: exact binomial expansion for the complement lower shadow and
direct enumeration of all (j+1)-sets using the lex-smallest subset.
Even at the rounded-up quarter/half sizes the shadow counts are
52,913 and 427,735, contradicting the purported .5325 and .7684
density lower bounds.

Every partition-density inequality remains valid:
`a_j=q_j/C(31,j)<=min(4,max(j-3,0))/4`. If at most four of the five
sizes are >=4, the sum of quarter weights is <=16 by the cap of 4.
If all five are >=4, their total size <=31 gives the same bound
31-3*5=16. The exact checker covers all 6,074 sorted size tuples.

Its cardinality is 2,147,186,030, exceeding the candidate P-size
2,146,910,774 at n=31 by 275,256. (The candidate itself is not proved
maximal here.) Because the family is a genuine shifted upset, all
correct upper-shadow constraints, even nonadjacent ones, hold.
**Thus even exact KK-coupled partition-density constraints alone
cannot prove the n=31 upper bound.**

This is emphatically not a counterexample to Kleitman: the family has
the explicit five disjoint members [1..4], [5..10], [11..17],
[18..24], [25..31]. Their exact one-based lex ranks in their layers
are 1, 440272, 2513296, 2626144, 2629575. The first two ranks are
within q4 and q6, and the others are in the full layer 7.
This exposes the needed non-density information: actual
cross-layer matching configurations. The next rung remains a
shifted-family maximality problem, as in draft #456; no new
row-certificate or maximality theorem is asserted.

Run `node kleitman_kk_falsifier.mjs`. Both direct enumeration and the
exact arithmetic passed in V8. No kernel replay is claimed.

### Corrected 5m+2 candidate

The supplied packet's numbers at n=17,22,27,32 use m=3,4,5,6
and threshold m+1, not m+2. With two marked points B and
`P={E: |E|+|E∩B|>=m+1}`, a disjoint five-tuple would consume at least
5(m+1) units of score, but the total score of the entire universe is
5m+4. Thus P is a valid lower witness (elementary written proof).
The independent binomial count is
`sum_{0<=i<=2,0<=j<=n-2,2i+j>=m+1} C(2,i) C(n-2,j)`.

| n | corrected P-size (lower bound only) |
|---:|---:|
| 17 | 130,464 |
| 22 | 4,187,685 |
| 27 | 134,144,044 |
| 32 | 4,294,134,756 |

The checker independently recomputes all four counts and rejects the
original threshold typo. No extension of the general maximality
theorem in [Chi–Kupavskii–Sokolov–Wang](https://arxiv.org/abs/2612.09792)
is claimed.
