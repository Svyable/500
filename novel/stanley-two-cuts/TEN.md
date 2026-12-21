# Two chains and the complete two-cut deck

For a tree with a unique centroid and every centroid branch of order at most
ten, the one- and two-edge component-size decks determine the number of
strictly nested pairs of every pair of fringe orders. This includes all
unique-centroid trees through order 22. The one-cut deck detects the
hypotheses. The [earlier reconstruction argument](README.md) still requires
rigidity at repeated sizes to pass from pair counts to isomorphism.

## Why the extra conditions hold

Root each tree at its centroid. For i < j let E(i,j) count order-i fringe
subtrees inside order-j fringe subtrees. Write d for the difference of the
two E tables. Use the slot equations and column sums of [SINGLETON.md](SINGLETON.md).

**Packing.** If j ≤ 2i, an order-j subtree contains at most one order-i
subtree since its own root uses a vertex. Write m,r for the common numbers
of i,j subtrees and x,y for the two values of E(i,j). In the second tree,
the r larger subtrees and the m−y smaller ones outside them are disjoint
and avoid the centroid. Thus

    (i+j)(x−y) ≤ i(m−y) + jr < n.

Swap the trees for the other inequality. This proves the bound in Geometry.

**Two chains.** Take all non-root subtrees of size at least n/3. There
cannot be three incomparable ones, since they would occupy at least n
vertices outside the centroid. Each contains a minimal member, and the
ancestors of each minimal member form a chain. No member contains two
minimal members because its size is less than n/2. Thus there are at most
two chains, with distinct chains disjoint.

Mark a size active if it occurs exactly once. A repeated large size occurs
once on each chain, so every pair involving it has the same nesting count
in both trees (zero for an absent partner, otherwise the multiplicity of
the partner). For an active size, color it by the XOR of its two chain
indices, choosing indices independently in the trees. Two active sizes
change nesting status exactly when their colors differ. Consequently the
nonzero differences on large sizes form a complete bipartite graph on
the active sizes, with absent and repeated sizes isolated.

## Elimination

* Up to 18 vertices use the earlier arguments.
* At 19 the equations give d(7,9) = −2d(8,9), but packing gives
  |d(7,9)| ≤ 1. At 20 the three entries on 7,8,9 vanish together
  because a cut cannot have a triangle.
* At 21 put (a,b,c,e) = (d(3,7),d(2,7),d(2,6),d(2,5)).
  In order 9–10, 8–10, 7–10, 8–9, 7–9, 7–8, 6–7 the entries are

      −a−b+e, c, a+c−e, a−e, −a+b, b−c+e, c−2e.

  Each has absolute value at most one. Exclude triangles on 7 through 10.
  If 7–8 and 9–10 change, then 8–9 or 8–10 changes. If 7–9 and 8–10
  change, then 8–9 or 9–10 changes. These follow by comparing the color
  of one endpoint with opposite colors. The resulting integer system
  forces all four parameters to vanish.
* At 22 through 27 the linear equations suffice. From 28 on, three
  distinct supported sizes sum to at most 8+9+10. Descend on the larger
  order as in the earlier proof.

Lean checks the algebraic implication from Kernel, Geometry and the earlier
packing assumptions. The passage from trees to these assumptions is the
mathematical argument above. No claim of a sharp cutoff, priority, or
resolution of Stanley's full conjecture is made.

Run from this directory with Lean 4.19.0.

    lean -o Base.olean Base.lean
    LEAN_PATH=. lean -o Singleton.olean Singleton.lean
    LEAN_PATH=. lean Ten.lean
    python3 generate_singleton.py --ten
