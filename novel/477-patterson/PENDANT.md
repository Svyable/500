# Graceful completion at a single vertex

Take **any** tree with n edges, and designate any vertex as hub.
Write e = n − deg(hub). For every m ≥ 6n², attach exactly e paths of
length two and m − n − 2e leaves, all at the hub, with all new vertices
distinct. The resulting tree has a graceful labeling with the hub at zero.
The original vertices other than the hub can be required to increase in
**any** prescribed parent-first order.

Equivalently, delete the hub first. The remaining n vertices form an
arbitrary rooted forest with e edges. Number them from 0 through n−1
in parent-first order. Record each root as its own parent. This is the
input convention of [Pendant.pendantCompletion](Pendant.lean).
It includes n = 0. The root markers represent edges to the hub.

## Proof

Start with the star labeled 0 through m. For each internal forest edge
with child label a and parent label p, put d = a − p. Replace the spokes
to a and d by the edges from a to p and from d to a+d. Their weights
are now d and a. The spoke to a+d stays put. Thus the edge weights as
a function of the positive child labels form an involution.

To make these simultaneous exchanges legal, set B = 2n². Choose the
label of vertex i in [B+2i², B+2(i+1)²). The labels lie in [B,2B),
the positive differences in (0,B), and the arm middles a+d below 3B.
At step i exclude at most three choices for each earlier vertex.

* Avoid repeating its difference.
* Avoid its arm middle as a vertex label.
* Avoid its arm middle as the new middle. The equation 2a−p = c
  forbids at most one a.

The new middle lies above all labels chosen so far. There are 4i+2
choices and at most 3i exclusions. The proof also allows redundant
exclusions for roots, whose formal difference is zero.

## How many arms are needed?

[Pendant.necessary](Pendant.lean) proves optimality **within the increasing,
involutive model**. An internal child a has weight d strictly below a.
By involutivity the vertex labeled d has weight a, greater than d.
It can be neither a spoke nor a forest vertex. Different internal edges
force different such outsiders. Hence at least e outside nonspokes are
required, attained by the construction. This does not optimize m.

## Scope and replay

The Lean model uses integer labels as vertices and one parent edge
per positive vertex. Rank descent gives a tree, and the weight involution
on 1 through m gives a permutation. Arms records the distinct leaves,
distinct middles, and exhaustion of outside nonspokes. The translation
from an abstract tree to an ordered parent array is written above.
There is no Mathlib SimpleGraph adapter here.

This is a restricted extension theorem for Atlas 477, not a proof of the
graceful tree conjecture on the original tree. For unrestricted embedding
with fewer than 4n edges see [Sethuraman, Ragukumar and Slater](https://doi.org/10.1016/j.disc.2016.07.009).
The constraint here is the shape and single attachment site of the added
paths. No priority claim is made.

Run `bash novel/477-patterson/check-pendant.sh` with Lean 4.36.0.
