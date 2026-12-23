# Three colours or a contradiction

Fix two coordinates a,b on finitely many labelled indices. A triple
of distinct indices is **constrained** if neither coordinate takes
three different values on it. The third coordinate must give that
triple all three colours. Repeated projected cells are allowed.

## The test

1. For each pair, collect the indices completing it to a constrained
   triple. Merge that list into one class. Keep all merges transitively.
2. Reject if any constrained triple now repeats a class. Otherwise accept.

That is the entire feasibility test. It uses only a and b. A union-find
implementation can process triples as they are found, storing one previous
tip per pair, then scan the triples again. Lean proves the criterion
with equivalence closure. It does not require a particular implementation.

## The proof

Two triples sharing a pair must give their opposite tips the same colour.
This proves necessity. For sufficiency, assume no triple collapsed.

**Even triples sharing just one index use the same three classes.**
Write them as xyz and xuv. If they share a second index we are done.
Otherwise suppose x and u agree in a. Pick a pair of xyz agreeing in b.
If that pair contains x, adding u gives another constrained triple.
If it is yz, adding u still works. Indeed y and z either agree in a,
or one agrees with x and hence u.

So u has the class of the remaining member of xyz. It cannot have the
class of x, since xuv survived. The new triple therefore shares the
pair xu with xuv, forcing the last class too.

The same proof works with either coordinate or either tip. The only
case left is that neither u nor v agrees with x in either coordinate.
Then u and v agree in both, so uvx and uvy merge x with y, a contradiction.

## Count

Join indices occurring in a common constrained triple. In each nontrivial
component the first triple supplies exactly three classes, and the lemma
propagates them throughout. Assign the colours to these classes in any
order. Every isolated index is free.

For r nontrivial components and f isolated indices the number of labelled
completions is **0 on rejection and 6^r · 3^f on acceptance**. This includes
empty inputs and sets of fewer than three indices. With at least three
indices, repeated full words automatically violate separation.

## Why transitivity matters

Take the eight edges of a bipartite eight-cycle in cyclic order as the
indices, with endpoints as coordinates. Constrained triples are three
consecutive edges. A single merge joins edges three steps apart and
never conflicts directly. But 0 merges with 3 and 3 with 6. Now the
triple 6,7,0 collapses. Lean checks this example in `closure_needed`.

## The boundary

With three fixed coordinates the implication already fails on five
indices. Read the last two columns as alternative completions.

| Index | a | b | e | c | d |
| --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 2 | 2 | 1 | 1 |
| 2 | 2 | 0 | 2 | 2 | 2 |
| 3 | 0 | 1 | 1 | 1 | 2 |
| 4 | 1 | 0 | 1 | 2 | 1 |

Triples 012 and 034 both need the final coordinate. The two completions
agree on 012 but swap colours 1 and 2 on 034. Two distinct triples on
four or fewer indices share at least two indices, so five is minimal
for this failure (the minimality observation is written only).

## Lean targets

[Recolor.lean](Recolor.lean) uses the original `Separates` predicate from
[Density.lean](Density.lean). In `Trifference.ThreeBlock.Recolor`,
`feasible` and `exact_count` are the projection-only results.
`classification` gives the unique permutation description relative to
any valid completion. `four_block_failure` verifies the five-index example.
No historical priority or unrestricted asymptotic claim is made.
