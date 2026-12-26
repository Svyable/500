# One matching slot left

Let F be r-uniform with matching number at most s on n ≥ (s+1)r points.
Reserve s−1 disjoint edges A. The residual R(A) consists of all F-edges
disjoint from every reserved edge. Any two residual edges intersect.

## When local centres give a global cover

[Residue.lean](Residue.lean) calls x flexible if every set of at most r
points avoiding x can be avoided by an edge of R(A). Every residual edge
then contains x, since a counterexample could itself be avoided.

**Transport.** Replace one reserved edge f by g meeting f. Suppose the
old centre x survives outside g and the new centre is y ≠ x. Take
z in their intersection f ∩ g. The old residual can avoid
(g − {z}) ∪ {y}. It already avoids z. This produces a new residual edge
missing y, a contradiction.

**Global cover.** Assume flexibility for every reservation extendible
to an s-matching. Pick such a matching M and mark each block f with
the centre for M − {f}. The marks are distinct. Suppose an edge e
misses them all. Among matchings with that property minimize the number
of blocks meeting e. Replace a block meeting e by an edge in its residual
avoiding e. The new block shares the old mark and transport preserves
every other mark. Minimality now forces all blocks to miss e, impossible.

**Recognition.** For saturated F the test is equivalent to being a full
s-star. Saturation means adding any missing edge creates a forbidden
matching. Conversely a star can choose its remaining r−1 points outside
the reservation, centre and forbidden set. The ground size ensures room.

Thus a saturated non-star has one nonempty residual on m = n−(s−1)r
points in which *every* point has degree at most

    binom(m−1,r−1) − binom(m−1−r,r−1).

A failed repair at x supplies a hitting set of size at most r avoiding
x. Every tail avoiding that set is absent from the link of x.

## One matching with a clique for each block

[Palette.lean](Palette.lean) starts with just one s-matching M. Write U
for its union. For each block f assume there are r−1 points V(f)
outside U such that every r-subset of f ∪ V(f) belongs to F. The
sets V(f) can vary and need not be disjoint.

**Compatibility.** If e meets f then e is contained in U ∪ V(f).
Otherwise reserve f for last and rebuild every other block g avoiding
e. Keep g minus e and replace its lost points from V(g), avoiding e
and all previously used replacements. Each earlier step fits since one
point of e remains in f. The last step fits because one point of e
lies outside U ∪ V(f). This gives s blocks disjoint from e.

**Counting.** Order the blocks and charge every edge to its first hit.
Every edge has a hit by maximality of the matching. With j blocks left,
the charge is bounded by

    binom(jr+r−1,r) − binom(jr−1,r).

Indeed only the remaining blocks and the current replacement set are
available, and the current block must be hit. Summing telescopes to
binom((s+1)r−1,r).

**Rigidity.** Equality fills the first layer for every ordering. For
r ≥ 3 take a point of V(f), one point of f and one of a different
block g. Complete them to an edge in the first layer for f. Compatibility
for g forces the outside point into V(g). All replacement sets coincide
and F is the full clique.

## Scope

PaletteEMC.counterexample combines the two tests. Any counterexample
extends to a saturated one having both the simultaneous degree loss above
and a block lacking a complete replacement clique in every s-matching.
These necessary conditions do not exclude all such families. The general
intermediate range remains unresolved here.

Run `bash check.sh` for the pinned build, axiom audit and module replays.
