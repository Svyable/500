# Mixed perfect hashing for arbitrary rectangles

Write F(m,n,q) for the maximum in [Mixed.md](Mixed.md). Fix q ≥ 4 and
put K=q+1. The alphabets may have unused symbols. All three sizes are
positive. Competitors may repeat a row–column pair.

**Status.** [Mixed.lean](Mixed.lean) proves the individual upper bounds
and exact two-parameter construction below. The uniform error estimate
and eventual periodicity are written proofs. No exact formula for every
finite rectangle or claim about the asymptotic ternary code problem.

## Formula for the leading term

Let b be the least positive integer with b(b+1) ≥ K. Then b ≥ 2 and
2b ≤ K. For each v from b through K−b put u=K−v. Draw the rays
n/m=u/v. Define H on the whole positive quadrant as follows.

* Above the steepest ray use H = n + (K−b)(b−1)m/b.
* Below the shallowest ray exchange m and n in that rule.
* Between the rays u/v and (u−1)/(v+1), use

      K H = u(u−1)m + v(v+1)n.

The formulas agree on each boundary, where H=um=vn. Both coefficients
are at least one. The graph is piecewise linear and homogeneous.

**Claim.** Uniformly over m,n, with B the largest edge count of one
layer construction for this q,

    H − 2B ≤ F(m,n,q) ≤ max(H, m+n+2q).

In particular the error is bounded independently of both dimensions.
On every fixed positive integer direction (M,N), the error
F(tM,tN,q)−tH(M,N) is eventually periodic in the integer t.

## Upper bound and exact points in the interior

Use the private symbol count in [Mixed.md](Mixed.md). For any integer d
the product (d−r)(d−r−1) is nonnegative. Use r=u−1 for rows and r=v
for columns. The two linear coefficients add to 2K. The constants
u(u−1) and v(v+1) are at least K. Thus private symbols are paid for
by exactly the same calculation, giving the interior inequality
(`adjacent_bound`).

For the steep region take v=b, u=K−v. For rows use the nonnegative
product (d−u)(vd−K(v−1)), and for columns use (d−v)(vd−K).
Indeed v(v−1)<K≤v(v+1), so the other root is within one of the
integer root in each case. The linear coefficients sum to 2vK.
The constant terms are Ku(v−1) and Kv, each at least Kv.
Divide by vK to get the steep bound (`outer_bound`). Exchange
coordinates for the other orientation.

A block at v has dimensions and size

    A_v = choose(q,v−1),  B_v = choose(q,v),  E_v = u A_v = v B_v.

Use any i copies at v and j at v+1, with disjoint row and column
alphabets and a shared palette. Triples spanning blocks separate by
row or column since each projected cell occurs at most once.
The upper bound is exact for their sum when the total size reaches
m+n+2q. This is `Blend.maximum`, with k=v−1. In particular for q=5
the exact value on (5i+10j,10i+10j) is 20i+30j whenever 5i+10j≥10.
Taking i=j=1 gives F(15,20,5)=50. For q=4 one gets F(4i+6j,6i+4j,4)
=12(i+j) when i+j≥4.

## Rounding and the outer construction (written)

Inside a sector decompose (m,n) into nonnegative real multiples of
the two boundary blocks. Round each multiplier down. The lost size is
less than 2B by linearity. Outside, say n/m≥u/v with v=b, reserve
one row. Use floor((m−1)/A_v) whole blocks and put one word in the
reserved row for every remaining column, all of one color. This is a
disjoint star with private columns. If x rows were left over, then
1≤x≤A_v and the loss is exactly u(v−1)x/v ≤ B. This proves the claim
on the error, including narrow rectangles.

## Why the error eventually repeats (written)

Work along a positive integer ray. For large t the optimal size exceeds
m+n+2q, since H−m−n grows linearly (q≥4). In the interior, if both coefficients
were one then u=v+1 and v(v+1)=2v+1, impossible for integral v.
The outer coefficient u(v−1)/v is strictly greater than one.

Keep the notation T for the survivors, t' for their count, and a,c,p
for the counts of private rows, columns and colors. Write H=αm+βn.
Let d,e be row and column degrees in T. At each edge define
slack K−p−d−e ≥ 0. Expanding the very same inequalities gives

    H−|S| ≥ (α−1)a + (β−1)c + (t'/K−1)p
             + (sum of edge slacks)/K + R.

Here R sums the nonnegative row and column products above over all
symbols except private ones, divided by K in the interior or vK outside.
This follows by summing the quadratic terms as the edge degree sums,
and using |S|≤t'+a+c+p. In particular t' grows at least linearly by
the rounding bound and a+c+p≤m+n+q. Hence p=0 eventually, since the
deficit stays bounded. Every projected cell is then simple by
`private_of_collision`.

In a closed interior sector, rationality of the two multipliers gives
a positive integer step D for which (DM,DN) is a whole sum of boundary
blocks. Adjoin these to any sufficiently large optimizer. Simplicity
makes the union separated. Thus F increases by at least DH(M,N).
The deficit on each residue class modulo D is nonincreasing, bounded
below by zero and lies on a fixed rational grid. It stabilizes.

In the strict steep region we also need a row on which arbitrarily
many new columns can be added. Here v=b. Only boundedly many rows have
degree greater than u, since the row product is strictly positive there
by v(v−1)<K, and all degrees are bounded by q (decoder). Hence
t'≤um+O_q(1). Also a is bounded since α>1. Consequently

    c ≥ |S|−t'−a ≥ n−um/v−O_q(1),

which grows linearly. Clone just one private column word onto as many
fresh columns as desired, keeping its row and color. Any triple
containing two members of the clone family (including the original)
has three different columns. A triple containing just one reduces to
the original by replacing the clone. This preserves simplicity.

Choose D so that DM is a multiple of A_v. Add DM/A_v disjoint blocks
and clone onto the remaining DN−DM·u/v new columns. This increases
size by exactly DH(M,N), so the same stabilization proof applies.
Exchange coordinates in the shallow region. The proof gives a period
but no effective onset or table of residue constants.

## Literature and scope

* [Mahdian, Theorem 2.17, citing reference 39](https://www.cs.toronto.edu/dcs/theses/MSc/1999-00/Mahdian.msc.pdf)
  records the strong edge coloring of subset graphs. The lower
  construction uses this established ingredient.
* [Fox, Huang and Sudakov, Theorem 1.2](https://www.math.emory.edu/~hhuan30/papers/induced-matchings_6.pdf)
  give the same balanced coefficients for graphs partitioned into
  equal induced matchings. Their proof of Theorem 1.5 also uses the
  endpoint degree bound. No novelty is claimed for those constants.
* [Distributing Hash Families with Few Rows](https://arxiv.org/abs/2101.02343)
  describes the heterogeneous perfect hash family terminology.
  Our parameter is the largest number of columns with three hash
  functions of range sizes m,n,q and strength three.

The candidate contribution is the aspect-dependent optimum up to
bounded error, its exact two-block mixtures and eventual periodicity
for fixed q with arbitrary projected collisions allowed. A targeted
search under these three terminologies found no identical theorem.
This is not a priority determination.

## Exact recurrence for a long side (Lean)

[Tail.lean](Tail.lean) proves `Tail.maximum_step`. For positive m,n,q,

    n > mq  implies  F(m,n+1,q) = F(m,n,q)+1.

In fact `Tail.shift` proves that for every s>mq, feasibility of size
s on n columns is equivalent to feasibility of s+1 on n+1 columns.
Represent the larger alphabet by adjoining one new symbol via Option.
Faithful labels are exactly distinct words in the product.

Above mq words two must agree on both row and color. Their columns
are private, since a third word reusing either would violate separation.
Clone one onto a fresh column for the forward step. In the reverse
direction discard one of the private words and relabel its now unused
column as the extra symbol. A single row with one word per column
gives at least n words, so the optimum is in this range when n>mq.
This recurrence makes no assumption on divisibility or layer sizes.
