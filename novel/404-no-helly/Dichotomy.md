# Which tile sizes admit a finite Helly bound?

Fix m ≥ 2. Let H(m) be the smallest positive h such that for every positive P
and every nonempty finite family of m-point integer sets, if each nonempty
subfamily of at most h members admits a common tiling complement of **least**
period P, the whole family does. The complement may vary between tests.

**Claim.** H(p) = 1 for prime p, H(p^k) = 2 for k ≥ 2, and H(m) is infinite
whenever m has at least two distinct prime factors. This is a paper proof.
The new part extends the six-point construction in [#258](https://github.com/Svyable/500/pull/258)
to arbitrary coprime label sizes. No priority claim or resolution of the
underlying Atlas problem is intended.

## Prime powers

Apply the [prime-power spectrum theorem](../426-period-spectrum/README.md)
at the fixed P. A pair test with one anchor suffices. For k = 1 the only
valuation level must equal v_p(P) − 1, so the individual tests already
force agreement. For k ≥ 2 take P = p^(k+1) and the two sets of base-p
strings on positions 0 through k, each allowing all digits except for one
position fixed at zero, respectively 0 and 1. Their difference valuation
sets are exactly the allowed positions by the first differing digit.
Both have maximum k and pass individually, but their level sets differ.

## Every other size

Write m = ab with coprime a ≥ 2 and b ≥ 3, by splitting off a full
prime power and ordering the factors. Fix k ≥ 1. Choose k+3 distinct odd
primes coprime to m as coordinate orders for U with coordinates
u = (x,y,w,z₁,…,zₖ). Set P = m |U|. Use CRT to identify residues with
ℤ/a × ℤ/b × U. Take least nonnegative representatives of the following
sets, with i and j ranging independently over the label groups.

* A has points (i,j; [i=0] eₓ + [j=0] eᵧ).
* D has points (i,j; [j=0] e_w).
* Bₕ has points (i,j; [i=0] e_{zₕ}) for each h.

Here e is the positive unit step. Each set represents every residue mod m
exactly once, hence tiles with mℤ. Unique sums modulo P are equivalent
to tiling the integers with the periodic lift, since a residue determines
the tile summand uniquely within its tile. Least period P means trivial
translation stabilizer in this group.

### Every deletion

Use the graph (p(u),q(u);u), with each label the indicator of its column.
Z denotes the z vector and Z′ deletes coordinate h.

| Omitted | p | q |
| --- | --- | --- |
| A | w=y=0 | x=0 and Z=0 |
| D | w=y=0 | w≠0 and x=0 and Z=0 |
| Bₕ | zₕ=w=y=0 | zₕ≠0 and x=0 and Z′=0 |

For retained Bᵢ, p ignores zᵢ, so the target determines the first tile label, then the base and the second label. For D start with
the second label because q ignores w. For A the switch (w or zₕ)
is unchanged. At zero q vanishes and p ignores x, so recover j, then y,
then i and x. Otherwise p vanishes and q ignores y, so reverse the order.

Multiplying any stabilizer by |U| kills its base part. A pure label
translation stabilizing a graph is zero, so coprimality kills both original
label components. The support of p projects to a singleton on every axis
it tests. The nonempty support of q does likewise on every remaining axis.
Thus all translation components vanish.

### The full family

For b ≥ 3 every difference of second labels can be realized with **both**
tile labels nonzero (avoid at most two forbidden choices). Hence two
complement points over the same base collide with D, whose first label
is free. Counting forces a graph over all of U.

A change in p along a positive zₕ step would cause a collision with Bₕ.
Use tile label zero at the starting point and the nonzero difference of
the two p values at the endpoint, matching the second labels freely.
Likewise D forces q independent of w. The same first-label test with A
along x works because both second tile labels can be nonzero. Therefore
p = p(y,w), q = q(x,y,Z).

Fix w,Z and write f(x) = q(x,y,Z), g(x) = q(x,y+1,Z).
If p agrees across these rows then f = g. Indeed any discrepancy gives
an A collision using identical nonzero first tile labels, and second tile
labels zero on the lower row and f(x) − g(x) on the upper.

If p changes, the same collision test forces

    f(x) = g(x+1) = g(x−1).

For the plus sign take first tile labels zero below and the lower minus
upper p difference above. For the minus sign take the upper minus lower
difference below and zero above. In either case a discrepancy in q would
supply the nonzero second tile label above. This works even for a = 2.
Since x has odd order, g is constant by the step of two, and f = g.

Thus q always ignores y. If p ignores y too, the y step stabilizes the
graph. Otherwise a changing pair at one w works for every Z. Since q
ignores w and y, constancy in x on that pair propagates everywhere, so
the x step stabilizes the graph. Both possibilities exclude least period P.

The argument actually classifies all common complements modulo P.
The graphs with p(y,w), q(x,Z) and either p independent of y or q
independent of x all work, by the same triangular decoding as above.
In particular, writing X,Y,W for the corresponding axis orders and R for
the product of the z orders, the exact number of common complements as
subsets of the cyclic group is

    a^W b^(XR) + a^(YW) b^R − a^W b^R.

The two terms count the two decoding orders, with their intersection
subtracted. No quotient by translations is taken.

There are k+2 essential tiles, with k arbitrary. P varies with k.
At this P the complex of compatible subfamilies is exactly the boundary
of a (k+1)-simplex. Thus the number of maximal compatible subfamilies
is unbounded at every such fixed m as well.

## Replay

Run `python3 dichotomy.py` for direct cyclic sumset and stabilizer tests.
Only x needs odd order in the proof, and the tests also use even y.
The replay checks the displayed witnesses including failure on the omitted
tile. The universal negative assertion follows from the collision proof.
