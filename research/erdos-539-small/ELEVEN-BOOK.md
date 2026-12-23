# Eleven points, nine cofactors

For eleven distinct positive integers A, the smallest possible size of
C(A)={a/gcd(a,b):a,b in A} is nine. Allowing zero does not alter the
exact minimum. Attainment: {2,4,6,9,12,18,27,36,54,81,162} gives
{1,2,3,4,6,9,18,27,81}. The positive case supplies the lower bound;
when zero belongs to A, the ten positive elements provide eight
cofactors and zero contributes a ninth.

The decisive new cut is deletion resilience. Suppose eleven valuation
vectors produce at most eight positive-part differences. The already
proved h(9)=8 forces every nine-point restriction to retain the entire
shadow set. For every projection of that shadow set, at least three
actual points must be available as sources of each projected feature,
and at least three as sinks. Otherwise deletion of their support would
remove the feature. In particular, the largest coordinate gap is
realized only from the highest to the lowest coordinate level, so
both extreme fibres have at least three points.

The cross-fibre and zero-budget inequalities leave eleven numerical
(r,b) profiles, where r is the number of coordinate levels and b is
the number of zero-coordinate shadows. If r=2 the distinct gap count
is trivially minimal. For the low-budget exceptional profiles
(r,b)=(3,4),(4,3), the total of eleven points forces every pair of
distinct level fibres to have combined size at least 7 and 5
respectively, so each positive gap needs at least two shadows. An extra
gap would exhaust the entire eight-shadow budget. In the remaining
profiles, an extra gap forces each positive gap to have a single
shadow. The pair-sum inequality or the total gap count then rules out
eleven points. Thus the number of distinct projected gaps equals the
number of coordinate levels. The generic rank-normalization theorem
from the nine-point proof gives exact positive rank differences.

All nonconstant coordinate histograms with their zero-budget b now
belong to thirteen explicit options. Encode the projected rank rows
in base seven. Whenever two of the eleven rows coincide, actual
distinct points supply another coordinate that separates them. The
successor search retains only rows consistent with the histogram,
eight-shadow and fibre budgets, and three-source/three-sink support.
All pruning is justified for actual configurations in ElevenActual.
In particular, no dimension, integer-magnitude or prime-support
cutoff enters the argument.

The finite closed quotient contains 327 states across layers
1, 13, 192, 121, 0. All its nodes have repeated rows, every computed
successor is represented by the stored child list and appears one
layer later, and the initial state is present. An actual hypothetical
counterexample could extend at every depth, contradicting closure.
ElevenFinish proves this implication for any certificate satisfying
those checks; ElevenComplete supplies the checked certificate and
the actual exact endpoints.

The source/sink support test is a special case of the stronger
witness-cover deletion lemma. Even two equal projected row codes can
be removed simultaneously from the rank list, with every key retained.
The slack version bounds the number of lost full or projected
features by the difference between the available budget and the
proved lower threshold for the surviving number of points.
These reusable lemmas are in TransversalResilience, ElevenDeletionCode,
and DefectResilience.

This is an exact finite threshold for Erdős #539. It neither settles
the unrestricted asymptotic minimum nor asserts historical priority.
The original cofactor/vector correspondence is due to Granville and
Roesler (1999); see NINE-BOOK.md for the source and scope.
