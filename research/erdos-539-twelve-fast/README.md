# Unit-slack certificate compression

**Theorem (Lean kernel verified):** Suppose K is a finite set of at least
eight occupied shadow keys, 0 belongs to K, every key has positive integral
weight w(k), and total weight is at most nine. If w(0)≥2, then K has exactly
eight keys, w(0)=2, and every nonzero key has weight 1.

This is a one-line budget after removing 0 and then any nonzero key:
each remaining key must consume at least one unit. In the near-full
multiplicity check, every repeated row forces the zero shadow to consume
at least two units. Therefore there is no reason to enumerate all positive
weight allocations at eight or nine keys. If there are no repeated rows,
the near-full condition is automatically admissible; otherwise only the
zero key can carry the one extra unit.

`fastMultiplicityOK_sound` proves that acceptance of the original
allocation test implies acceptance of the new fast filter.
`checkBlockFast_sound` proves that the faster recursion accepting a
whole block implies acceptance of the original checker, preserving all
old exact node statements and the existing final composition. This is
a deterministic proof-preserving replacement, not a random fingerprint.

The independent audit enumerates exactly 22,796 near-full cases in small
one- and two-coordinate domains, compares both predicates, and rejects a
deliberately duplicated-row mutant. Both normal and optimized Python pass.
Local Python evaluation was about 2.4–2.7× faster; this is not a Lean timing
claim.

The new checker is tested on a difficult original node (21), with source
certificates unchanged. The hosted proof run measures the old and new
node on the same job. The remainder of the current 148-node candidate is
not replaced until that exact comparison succeeds. Do not infer h(12)
from this optimization alone.
