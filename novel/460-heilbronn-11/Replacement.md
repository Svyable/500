# Global one-point replacement for Goldberg's eleven points

Lean 4.36.0 replay passed with standard axioms. Run `bash replacement.sh` here.
The input coordinates come from Goldberg.lean. No priority claim.

Delete any one point p. Keep the other ten fixed. Any replacement preserving
triangle area at least 1/27 must equal p. The Lean target global_replacement
uses arbitrary positive common denominator d, so the replacement in the unit
square is (x/(6d), y/(9d)). It imposes no displacement bound.

For retained points a,b split on the sign of the determinant. At threshold
the new point lies in one of two closed half-planes. Intersect each branch
with the current rectangle or polygon. The generated proofs use a subset of
the available pairs and finish each leaf by integer linear arithmetic.
The search considered intersections of every two nonparallel constraint
boundaries and tested feasibility by cross multiplication. Across the eleven
trees all 168 leaves were empty or had only the deleted point as a vertex.
The search is unnecessary for replay.

The real-coordinate extension is a written argument. Each branch is a bounded
intersection of rational closed half-planes. A nonempty such intersection
is the convex hull of its vertices, including in dimensions zero and one.
Every vertex is rational by solving two independent boundary equations.
Thus uniqueness over rational points implies uniqueness over real points.

This resolves only the one-point replacement question for rational replacements. It does
not preclude a simultaneous rearrangement of multiple points or establish
the unrestricted optimum.
