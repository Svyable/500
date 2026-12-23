# Erdős 327, first density via prime classes

Write f₁(N) for the largest size of a subset of {1,…,N} with
x+y ∤ xy for distinct elements. The target in [AuditFirst.lean](AuditFirst.lean)
is 1,000,000 f₁(N) < 729,747 N for all sufficiently large N.
This gives a non-strict upper bound for the limsup. The doubled condition
has a separate certificate in [the shared grid](../erdos-327-double-cover/grid.py)
at 728907 per million. Neither bound gives the exact density.

## One suffix for 72 classes

Let D be the product of the primes through 89. Write an integer uniquely as
ms where m is coprime to D and s has only prime factors through 89.
A missing ms belongs to exactly one such m. For each m, take q to be the
first prime from 97 through 499 dividing m, or 1 if there is none.

If x+y divides qxy then mx+my divides (mx)(my), since q divides m.
Thus a clique on these smooth vertices forces all but one of the scaled
numbers out of the set. Increasing the multiplier from 1 to q preserves
every old clique. This gives a simple way to share work across classes.

* Search for 700 omission thresholds separately in each class.
* At threshold 3045, switch to the original packing with 701 omissions.
  The whole packing is replaced, so the new one may reuse old vertices.
* For all classes use the same remaining 74,588 increments through 3,000,000.
  The right child of the cut must pay for the full 701 before earning
  any further increments. No continuity of the cliques is assumed.

For a prime class q write m=qr. The integer r is coprime to H, the
product of D and all earlier primes on the list. It may still be divisible
by q. For the residual class q=1 include all primes on the list in H.
A threshold b contributes at least floor(N/(bqH)) φ(H) omissions.
The Lean proof rounds 1/b down at scale 10¹⁰ and rounds the class
contribution down again at scale 10¹⁶. The sum is strictly greater than
0.270253. The finite sum of rounding errors is absorbed for large N.
There is no infinite tail estimate or assumption of search optimality.

## Verification

[Layers.lean](Layers.lean) proves the scaling, class split, rounding and
assembly lemmas on top of the [clique verifier](../erdos-327-double-cover/).
[The workflow](../../.github/workflows/rough-layers.yml) pins mathlib,
regenerates the streams, and uses 16 independent batches. Their cache keys
include Lean's version, the verifier, slot map, replay script, assignments,
and all assigned source files. Section imports and the final join force
coverage. The final declaration is checked against a separately written
statement, replayed with leanchecker and audited for transitive axioms.
See the [original notes](../erdos-327-double-cover/README.md) for prior work.
