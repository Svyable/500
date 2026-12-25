# Two spare vertices and the Erdős matching problem

See [moving centres](MOVING.md) for the graph theorem and the sharp limit on weighted certificates.

See [arbitrary matching numbers](GENERAL.md) for exact ranges and the quantitative cover theorem.

Let F be any family of r-sets on 3r+1 vertices, r ≥ 2, with no three
pairwise disjoint members. Choose **any** two centres p,q. Call the edges
avoiding both centres outside edges. Mark both endpoints of a disjoint
outside pair if replacing a vertex of either edge by a vertex of the other
produces another outside edge. Count each marked edge once, giving M.

**TwoSpares.two_spares** proves

    2 |F| ≤ 2 S + M,       S = 2 C(3r−1,r−1) + C(3r−1,r−2).

Thus every unit of excess over the two-star forces two distinct marked
edges for every choice of centres. This also bounds families where
disjoint outside pairs exist but none permits an exchange.
**intersecting_bound** and **sharp** give the exact maximum S when
the outside family is intersecting. The two-star consists of all sets
meeting the centres. For instance, at rank eight on 25 vertices the
restricted maximum is 591261.

## Proof

Set k = r−1. A k-set has two possible links, obtained by adjoining p
or q. Write D for the total number of missing links, and E for the
outside family. It suffices to prove 2|E|−M ≤ 2D.

Partition the noncentres into three k-sets and two spare vertices.
Each row is a k-set. Each column adjoins one of the spares. Give each
present outside edge weight two, reduced to one if marked.

* Two rows together weigh at most four. With at most two hits this is
  immediate. With three or four, each occupied diagonal has a third
  corner witnessing an exchange. Its endpoints together weigh two.
* A row with a hit forces two missing links among the other two rows.
  Each of the two ways of assigning distinct centres to those rows
  must fail, since the hit is disjoint from both links.
* With one or two active rows the weight is at most four and at least
  two links are missing. With three, sum the three pair inequalities.
  The weight is at most six and at least three links are missing.

Average over permutations. Each of the six cells is a uniform r-set,
each of the three rows a uniform k-set. There are exactly twice as
many r-sets as k-sets on 3k+2 vertices, so the common factor cancels.
The Lean proof uses finite sums throughout. In fact **excess** needs
only the conflicts involving one outside edge and two links.

## Scope and verification

This is a partial result for the [Erdős matching conjecture](https://arxiv.org/abs/2404.12971).
The estimate leaves a positive allowance for marked edges. It does
not exclude an unrestricted counterexample. No priority claim.

Run `bash check.sh` for pinned dependencies, elaboration, transitive
axiom checks and leanchecker replay. With the pinned Mathlib artifacts
already on an absolute LEAN_PATH use `bash check.sh --prepared`.

## Recovering the cost of exchanges

Let B count distinct (r−2)-sets outside the centres disjoint from
some disjoint pair in E. Every one of these sets rules out an edge
containing both centres. These losses are separate from the missing
single-centre links. For any subfamily U of E, **recovery** proves

    2(|F| + B) ≤ 2 S + 2|E ∖ U| + M(U).

The blocked sets are computed before taking U. A single disjoint
pair leaves r−1 unused vertices outside the centres, giving B ≥ r−1.
Hence if deleting at most r−1 outside edges destroys all exchanges,
the sharp bound |F| ≤ S follows (**small_cover**). This includes
families with disjoint outside edges and exchanges.

## Counting exchange pairs instead of endpoints

Let P count ordered disjoint pairs of outside edges that admit an
exchange in at least one direction. Each ordered pair counts only
once, irrespective of the number of possible exchanges. Put
C = binom(2r−1,r). The theorem **pair_pressure** gives

    C (|F| + B) ≤ C S + P.

To see this, give every hit weight one. Two rows together have at
most two hits plus the number of occupied diagonals admitting an
exchange. Indeed, with three hits one diagonal has an exchange and
with four both do. For up to two active rows apply this inequality
once, using the two forced missing links if there is any hit. For
three active rows sum the three inequalities and divide by two.
Thus the number of hits is at most the number of missing links plus
the number of exchange diagonals.

Each of the six diagonals, oriented cyclically by its rows, is a
uniform ordered disjoint pair. Fix its first cell. Permuting the
complement moves the opposite cell through the C possible partners.
Averaging as above now gives exactly the displayed coefficient.

In particular a violation by t ≥ 1 forces P ≥ C(r−1+t) for every
choice of centres (**obstruction**). At r = 8, a choice with fewer
than 51480 ordered exchange pairs suffices to prove the sharp upper
bound 591261 (**rank_eight**). The remaining case has many exchange
pairs for every choice of centres. None of these estimates proves
that this case is impossible.

## Packing the blocked faces

There is a stronger threshold. Write k = r−1 ≥ 2. Call a k-set a
candidate remainder if all its (k−1)-subsets are blocked, and let R
count these candidates. A disjoint outside pair leaves such a remainder.
For each remainder its first edge determines its second. Consequently

    P ≤ C(2r,r) R = 2 C R.

Here C(2r,r) denotes the binomial coefficient and the unadorned C
is binom(2r−1,r). Now two distinct faces of one candidate recover it
by taking their union. Counting ordered pairs of faces gives

    R k(k−1) ≤ B(B−1).

If |F| ≥ S+t for t ≥ 1, the earlier bound implies B+t ≤ 2R.
Combining gives B ≥ binom(k,2)+2. Thus **quadratic_obstruction** forces

    P ≥ binom(2r−1,r) (binom(r−1,2) + 2 + t).

At rank eight **rank_eight_packing** raises the sufficient threshold
from 51480 to 154440. The conclusion holds if even one centre pair
has fewer than 154440 ordered exchange pairs.
