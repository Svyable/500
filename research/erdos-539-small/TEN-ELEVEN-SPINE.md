# Ten points, eight cofactors; the eleven-point deletion spine

The ten-point exact threshold is also 8. The lower bound follows by restricting
a ten-element set to nine elements and using the already proved exact h(9)=8.
The matching witness is {4,6,8,9,12,18,24,27,36,54}; its cofactor set is
{1,2,3,4,6,8,9,27}. This proves both positive and zero-inclusive versions.
The ten-point result is an immediate sequel of the nontrivial nine-point
lower bound, not an independent breakthrough.

## A structural consequence of an exact threshold

Suppose all n-element vector sets have at least q shadows, and F has at
least n points with at most q shadows. Every subset of F of size >=n
has the same shadow set. This is exact deletion resilience; it survives
any projection of the shadows, even non-injective ones. Each projected
shadow must be supported by at least |F|-n+1 distinct sources and at least
that many distinct sinks. Otherwise deleting those sources or sinks
down to n points would remove it. A maximal coordinate gap forces both
extreme fibres to have that size.

For a hypothetical 11-point set with <=8 positive-part shadows, deleting
any two points preserves every shadow, so each projected shadow needs
at least three sources and sinks. In particular each nonconstant
coordinate's lowest and highest fibres have at least three points.

Combining the cross-fibre inequalities with the eight-shadow budget
forces exact arithmetic rank differences in every active coordinate
and restricts the coordinate histograms to thirteen possibilities.
Nine's generic normalized-gap theorem is reused. The proof of the
thirteen-option catalog is elementary integer arithmetic over the
possible r,b profiles after imposing extreme-fibre support >=3.

The supported successor function retains only projected states that
satisfy the actual three-source/three-sink support condition, in addition
to the rank-gap and fibre budgets. ElevenActual proves completeness of
this pruning for a hypothetical eleven-point counterexample.

ElevenFinish.eleven_from_certificate is a conditional implication:
a finite closed checked successor certificate would establish h(11)>=9.
The unrestricted h(11) lower bound is **not asserted by this module**.
The explicit upper witness {2,4,6,9,12,18,27,36,54,81,162} has nine
cofactors and is Lean-checked. Thus this stage gives 8<=h(11)<=9,
and an exact finite verification target. There is no bounded-prime or
bounded-magnitude premise, and no historical priority claim.

**Follow-up:** the conditional graph boundary of this module is discharged
by the separately checked ElevenComplete module. See ELEVEN-BOOK.md for
the exact eleven-point result and complete finite certificate.
