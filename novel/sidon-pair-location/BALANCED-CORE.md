# Balanced-label obstruction for Sidon insertion

New candidate extending the certified exterior repair (PR #42, head
2e620706ea1ad2af81b12d3043d2e99caaecb2f5). The former exterior condition
excludes directed cycles by monotone distance. The new mechanism allows
interior candidates and uses arithmetic conservation instead.

Let L be a nonempty duplicate-free residual list of normalized mixed
collisions x+h=b+c of a strong Sidon set A, with x outside A (not
necessarily outside its interval). If every certificate has at least two
distinct neighbors under shared labels, each must have an incoming
head-tail neighbor: its outgoing neighbor is unique by tail ownership.
Choose one predecessor per vertex. These choices are injective by
outgoing uniqueness, and form a permutation of L by finiteness. For
each vertex p, remove the matched predecessor head from its two tail
slots, leaving a supplementary label s(p) in A. Tail ownership implies
the s(p) are distinct even when the tail is diagonal. The equations
x+p.head=pred(p).head+s(p) sum to

    |L|*x = sum_{p in L} s(p).

Thus the labels in A include a nonempty distinct subset of size |L|
with arithmetic mean x. This is an unconditional necessary condition
for any leafless residual, not a converse. In particular if no
nonempty distinct subset of A averages x, all residual states have a
leaf. That hypothesis also rules out the midpoint obstruction, so
the exact full insertion budget recurrence works on every nonempty
residual state, with strict decrease and preserved validity.

Concrete interval consequence: if H is the largest old label, m an
upper bound on all other labels, and (H+m)/2 < x < H, then no subset
mean equals x. Every singleton is different from x; a subset of size
>=2 has average at most (H+m)/2. Hence exact leaf repair extends to a
strictly interior band. Reflection gives the analogous lower band
mathematically (not separately formalized here). Example A={0,1,3,7},
x=6 has two mixed collisions (0;3,3),(1;0,7) and is strictly interior.

This does not solve the parent Sidon extremal conjecture. It is a
complete finite structural/algorithmic variant, with classical graph
and mean arguments combined with the previous exact ownership theorem.
Internal duplicate boundary: #36 general matching formula and #42
exterior leaf recurrence already exist; the new claim is the balanced
old-label witness and near-top extension. No mathematical priority or
Palomar registration claim.

Independent Python enumeration actually executed on A subset {0..12}
of size 1..6, x in 0..13: 7,093 candidates, 6,954 nonempty residuals,
5,531 candidates with no subset mean, 650 strict near-top cases, 26
leafless residuals. All witnesses and obstructions passed. Checker
replays all cases. Lean certification requires the dedicated workflow
at the exact new head.
