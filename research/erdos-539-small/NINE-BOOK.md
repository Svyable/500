# Nine points, eight cofactors

For a finite set of positive integers A let C(A) = {a/gcd(a,b): a,b in A}.
The exact minimum of |C(A)| for |A|=9 is 8. The same holds if zero is allowed.
This is an exact finite threshold for Erdős #539, not the unrestricted asymptotic problem.

The upper bound is attained by A = {2,3,4,6,9,12,18,27,81}: the cofactor set is
{1,2,3,4,6,9,27,81}. The lower bound uses no bound on the integers or on their prime support.

## The mechanism: quotient by coordinate ranks

Take the prime-valuation vectors F. The positive-part differences (x-y)_+
are precisely the valuation shadows of the cofactors. Suppose nine distinct
vectors produce at most seven shadows. Pick any nonconstant coordinate.
Let r be its number of occupied levels, b the number of shadows with zero
in that coordinate. Every level fibre and every pair of distinct level fibres
uses part of the available seven-shadow budget. The inequalities in
NineCatalog force the minimum possible number r of distinct gap levels
and hence an arithmetic progression of coordinate levels. Thus positive
differences are exactly differences of ranks. The histogram of nine points
and the zero-shadow budget belong to the explicit catalog of twenty options.

This is the reduction that removes any ambient dimension or magnitude cutoff.
A finite state is the sorted nine projected rank codes, together with the
zero-shadow budget for each retained coordinate. At a repeated rank code
there are distinct actual vectors, so a new coordinate can separate them.
Its histogram is in the catalog. Extend the state by distributing the
catalog ranks among the nine rows. Positive-part difference codes use base
six; no carries or collisions. At most seven distinct codes can appear,
with the zero/nonzero counts bounded in each coordinate by b and 7-b.
Moreover a fibre of s repeated projected rows needs at least h(s) distinct
shadows, only the zero projected code shared with the outside shadows.
Use the already established small thresholds to prune the partial row
assignments. The exact monotonicity and completeness of this pruning are
proved in NineSearch and NineActual, not assumed by the certificate.

## The finite remainder

From the all-zero initial state, every successor of every retained state
is covered by the kernel-checked transition function and stored child list. The closed certificate
contains 307 nodes: 1, 20, 260, 26 at depths zero through three and none at
depth four. No node has distinct nine rows. Every proposed successor is
linked to the next level; the initial node is present; there is no node
at depth five. Actual nine-point configurations with <=7 shadows could
extend forever (by separating a duplicate), in contradiction to the closed
graph. NineFinish.nine_from_certificate proves this implication for any
closed certificate and any prime-coordinate type.

NineComplete.nine_shadow_bound, nine_exact_positive and nine_exact
are the resulting unconditional endpoints. The zero-inclusive case follows
from the eight-positive-point bound plus the additional zero cofactor.
The supplied graph is independently matched to the trace by audit_nine.py.
The mathematical completeness and the exhaustion itself are checked by
ordinary Lean kernel reduction; there is no solver or native computation
in the proof trust base.

Scope: exact nine-point threshold only, literature priority not established.

## Sources and priority

The positive-part vector model is classical: Andrew Granville and Friedrich
Roesler, "The Set of Differences of a Given Set", American Mathematical
Monthly 106 (1999), 338–344,
https://dms.umontreal.ca/~andrew/PDF/Roesler.pdf.
Existing general bounds include the stronger square-root lower bound
registered at https://palomar-registry.org/entry?id=PALOMAR-2026-12-21-000005.
These are not claimed as new here. The finite quotient uses the prior
eight-point result in this PR. A focused exact-value search found no primary
source giving h(9)=8, but that is not a proof of priority.
