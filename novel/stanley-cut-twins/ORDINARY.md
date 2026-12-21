# Ordinary graph counterexamples at every depth

At depth d, the two trees have order 8·4^d−1 and equal component-size
multiplicities for every cut count k with k+2 ≤ 2^(d+1). At depth 3 this
gives 511 vertices through 14 cuts, below the predicted 766 in Conjecture 15
of [Aliste-Prieto, de Mier and Zamora](https://arxiv.org/abs/2002.08186).
At depth 4 it gives 2,047 vertices through 30 cuts. The true minima and
Stanley's unrestricted conjecture remain separate questions.

## Why the coefficient transfer works

1. **Actual cuts.** Orient each edge toward the root. Every cut is exactly
   a mask on the original edges, and each surviving component is the
   fibre of its highest reachable vertex. There are exactly k+1 components
   after k cuts.
2. **Remove redundant written orientations.** The original recurrence
   counts the two displayed orientations of each binary fork. Dividing
   by its known, size-dependent power of two gives the literal weighted
   sum over ordinary cuts and their component colourings.
3. **Read the coloured coefficients.** One radix encodes the ordered
   vector of colour multiplicities; a second recovers its exact
   coefficient without carries. Both radices are chosen larger than the
   relevant finite counts, not by sampling.
4. **Uncolour and cancel.** Choose a cut with the desired component-size
   partition and colour its components distinctly. A colour histogram
   using all k+1 colours can arise only by putting one colour on each
   component. Moreover, any two matching cuts have equal numbers of
   assignments for this histogram: pair their equal-sized components
   and transport the colour assignments in both directions. The positive
   common fibre size cancels from the equal coloured coefficients.
   If a profile is absent, support equality gives zero on both sides.
5. **Forget the root.** In a nontrivial full binary tree, the root is its
   only degree-two vertex. Any ordinary graph isomorphism must fix it,
   then restrict to the two components left after deleting its incident
   edges. This recursively yields the original rooted isomorphism,
   which the tower proof excludes.

## Lean endpoints

- `CutTwins.Graph.Painted.book_tower` proves the all-depth formula.
- `CutTwins.Graph.Painted.witness14` bundles the ordinary graph properties
  and the numerical strict inequality at depth three.

- `CutTwins.Graph.Painted.conjecture15_falsifier`: ordinary connected,
  acyclic, subcubic graphs, exact order, nonisomorphism, and equality of all
  uncoloured component-size partition coefficients through 30 cuts.
- `CutTwins.Graph.Painted.partitionCoeff_twins`: all tower depths at the
  cut grades covered by the sharpened recurrence.
- `CutTwins.Graph.Painted.histogram_factorization`: uncolouring identity
  with a strictly positive common assignment count.

Acyclicity is certified by peeling: every nonempty finite set of vertices
has a maximum-depth vertex with at most one neighbour in that set. A cycle
would violate this property on its vertex set. The implementation uses the
repo's ordinary graph model, not a Mathlib `SimpleGraph` adapter.
