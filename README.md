# Quarter-density book numbers in triangle-covered graphs

**Submission snapshot. Not a merge target.**

One exact theorem in Formal Conjectures' #80 vocabulary combines the infinite
family f_{1/4}(12k+4)=2k+1 (k≥1) with f(5)=2, f(11)=3, f(17)=4.
The definitions are copied from FC commit 2413e93dbd558c851e41a1e31b7f39c20568e909,
Apache-2.0. FCBridge is the transport between its unordered-triangle
SimpleGraph definitions and the original finite-list source. The exact-head
workflow builds the Lean 4.36 port, audits axioms, runs Comparator with the
Lean, NanoDa and con-ron kernels, and runs the official Palomar mechanical
preflight. Comparator names no definition holes, so the five FC definitions
are compared in full, bodies included.

Credit for the lower bounds: Bollobás–Nikiforov, Books in graphs, Theorem 7
already gives f(1/4, n) >= ceil(n/6) in this triangle-covered model, which is
2k+1 at n = 12k+4 (their Theorem 1 is adapted here). The new content of the
residue family is the matching construction at full density n²/4. The values
at 5, 11 and 17 exceed ceil(n/6). Edwards and Khadžiivanov–Nikiforov give the
classical n/6 book bound above n²/4 edges without the triangle condition.

Original verified proof pin: c575399ac49a21f73b6d685fd3cd7cd40d70d3bb,
Svyable/500 PR #497, exact CI 51745553572/job159966266086 (two independent
kernel replays, 105 named standard-only audits, no sorry, no native_decide).
This branch has a separate clean submission surface; the source history
and original proof pin are preserved.

Prior-art boundary: FC #80 part i links PALOMAR-2026-12-16-000003 (Fox–Loh
subpolynomial construction); FC #600 links PALOMAR-2026-12-03-000122
(Ruzsa–Szemerédi variant). Neither is the present exact quarter-density
endpoint. Search of FC open/closed PRs and recent registry theorem names
did not surface these exact values; specialist and complete historical
priority review remain outstanding. The ordinary, not necessarily
triangle-covered, book extremal theorem above n²/4 edges is classical
(Edwards, Khadžiivanov–Nikiforov); it is not the same model. No claim of first proof or full conjecture resolution.

No registry action is requested; this branch is an isolated preflight package, not a merge target.
