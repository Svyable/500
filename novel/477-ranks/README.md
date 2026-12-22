# Atlas 477 · No fixed budget of rank changes suffices

[Stitch.unbounded](Solution.lean) proves the [unbounded repair statement](Target.lean)
with the new label completely free. It replaces the subsequence argument in
[the earlier note](../477-stitch/LIMIT.md) by finite integer inequalities.

Fix K ≥ 0, b = K+1 and d = 2b+1. Use the
[column tree](../477-stitch/README.md) with d columns and 2t rows.
Write m = 2td. Attach one leaf to the low vertex in column zero, row t.
The theorem gives a threshold such that **for every t at least that
large** the following hold on the fixed vertex IDs.

1. The original row labeling is graceful.
2. The extended tree admits a graceful labeling.
3. Every such labeling changes more than K old ranks after the new
   label is removed and the remaining labels are compressed.

The proof uses the sufficient threshold
`1 + 1000 (d+2) 100^(K+(3+2K)^2)`. It is deliberately loose.
The labelings have no weight-cycle restriction. A labeling at a different
parent need not have this obstruction, as [Control.lean](Control.lean)
shows. This theorem is compatible with every tree being graceful.

The formal model is the edge list in [Spec.lean](../477-stitch/Spec.lean).
The graph description follows directly from joining disjoint paths by
one edge at each join. The Lean statement uses full vertex and weight
permutations on these lists. It does not quantify over Mathlib SimpleGraph.

## The finite argument

The old and new labels lie in 0 through 2m−1 and 0 through 2m respectively.
Assume at most K edits. The earlier disjoint collision theorem forces
the new label within d of an end or the middle. Measure a label's radius
by distance from m. Neighbors originally have almost equal radii and
opposite sides. Only the first and last rows can depart from degree two.

* [Count](Count.lean) and [Shape](Shape.lean) establish forest and degree
  counts for the actual edge lists. A nonempty set of s vertices contains
  at most s−1 edges. An interior set has degree sum exactly 2s.
* [Scale](Scale.lean) lists the edit distances and all pairwise gaps
  among the old and new radii at edited vertices and three markers
  0, m, floor(m/4). With one more geometric interval than entries, some
  interval (W,100W] is empty. Take R to be the largest radius of either
  endpoint of a move larger than W, including the marker m for an end
  insertion or floor(m/4) otherwise.
* [Local](Local.lean) and [Ledger](Ledger.lean) count vertices of radius
  at least R−5W and edges of weight at least 2R−14W. Compare the old
  vertices after opening the insertion slot. Compare old weights directly
  at an end, or shifted by one in the middle. On each edge the new count
  plus the indicator of touching a departing vertex is at most the old
  count plus the indicator that both endpoints arrive.
* [Balance](Balance.lean) uses the two permutations to equate the numbers
  of arrivals and departures. For s positive, the arriving vertices gain
  at most s−1 internal edges. Departures cost at least s edges. Whenever
  the new edge could pay for a net loss, the departing vertices are
  interior and cost at least s+1 edges. So no vertex can cross the cutoff.
* With membership fixed, lost edges are exactly the boundary of the
  high vertices switching sides. A nonempty proper set has a nonempty
  boundary. In the only case where a loss could be paid, this boundary
  is even by the degree sum, so one new edge cannot pay for it.
  [Peak](Peak.lean) and [Close](Close.lean) show that the defining
  maximum or its marker now gives a contradiction.

## Verification

Run `bash novel/477-ranks/check.sh` with Lean 4.36.0. The script builds in
a fresh directory, rejects proof admissions, treats warnings as errors in
proofs, replays all modules with leanchecker, checks transitive axioms and
compares the exported theorem to the separate statement with Comparator.
Only the generated challenge uses a placeholder. The negative control
changes the conclusion of the zero-parent example and requires a rejection
by decision on a false proposition.

## Separate exchange experiment

Compile `g++ -std=c++17 -O3 novel/477-ranks/exchange.cpp -o /tmp/exchange`
and run `/tmp/exchange 20`. The argument is a vertex count (2 through 20).
Start at the singleton. Append maximum rank n−1 to zero, optionally move
one edge to another pair of the same absolute difference preserving a
tree, and optionally complement all labels. Old ranks need not retain
the same abstract graph when an edge moves.

All target shapes are generated separately by attaching leaves at every
vertex and deduplicating via centroid-rooted parentheses. Two forward
witness searches keep a small sample per shape. For residual shapes,
a reverse search assigns edges by descending length, then tries to undo
the last exchange and remove the maximum. Union-find checks each retained
transition. A reported residual is inconclusive. This is a finite C++
experiment, outside the Lean proof. Neither universal reachability nor a
counterexample to the Graceful Tree Conjecture is established.

Through order 20 the search found a history for every shape, including
all 823,065 at order 20. A second ordering for difficult residuals reads
the target directly from its parentheses code. Fixed endpoints reserve
their remaining lengths, and an assigned vertex needs enough unused
labels within the current length bound for its unassigned neighbors.
The pruning and search budgets affect the ability to find witnesses.
The transition checks do not rely on completeness of those heuristics.
