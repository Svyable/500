# C9 LOSS4 / PP=2 finite residual kernel checker

Scope: only the 21 specific residual mask frames listed in the independent ledger at
[d16d2faf](https://github.com/Svyable/500/blob/d16d2faf51ae7987ed976f940aa01b448f517eba/novel/934-noncubic-edge-diameter/C9-R2-RESIDUAL.md).
No arbitrary native graph labelling theorem, no proof that the frame list is exhaustive
for all native graphs, and no exclusion of every m7/48-edge obstruction is asserted.

Positive children are 0..9: the two shared pairs first, followed by remaining singleton
slots by increasing spoke representative. Blank labels are 0..5. The graph index is
cycle 0..8, spokes 9..15, positives 16..25, blanks 26..31. A completion has a canonical
two-element list of unordered positive-positive edges, one Boolean BB shape
(false matching {01,23}; true path {01,12}), and six increasing lists of cross-neighbors,
one per blank. Degrees, ordered tariff cost, and cycle-arc coverage are checked
exactly as encoded. Arc masks are bitsets on indices of cycle edges.

The proof uses `valid_implies_search`: every explicit checker-accepted completion is
represented by the exhaustive search over finite list domains, with matching sequential
degree, girth and BB coverage steps. No pruning heuristic is assumed sound. Each of
the 21 frame rejections is a separate kernel decision. `noCompletion` combines them.
A relaxed positive control (all arc coverage checks disabled) retains the exact same
degrees, tariff and incremental girth checks and has an accepted explicit completion
on frame0; the same completion is rejected with coverage required. This is a local
clause control, not a graph with the target small edge diameter.

An independent JS replay with fixed blank order produced 11,466 cost+degree candidates,
7,952 girth survivors, 986 PP arc survivors, 1,972 BB shape candidates, 837 empty domains,
4,638 DFS nodes, zero successful leaves. This is supplementary, not the proof. The
subsequent native graph transport must establish that every actual completion admits
these exact labels and satisfies all finite checker constraints, including the
arc4/arc2 orientation, graph path checks and fixed BB shape symmetry. The separate
native owner is addressing that bridge.

Lean 4.36.0; standard library only. No Mathlib cache or native graph replay required
for this isolated check. Status pending exact hosted compilation and fresh replay.
