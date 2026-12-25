# Quarter-density book numbers in triangle-covered graphs

**Submission-only candidate; do not merge or submit until verification.**

One exact theorem in Formal Conjectures' #80 vocabulary combines the infinite
family f_{1/4}(12k+4)=2k+1 (k≥1) with f(5)=2, f(11)=3, f(17)=4.
The definitions are copied from FC commit 2413e93dbd558c851e41a1e31b7f39c20568e909,
Apache-2.0. FCBridge is the transport between its unordered-triangle
SimpleGraph definitions and the original finite-list source. The transport,
Lean 4.36 port and official Comparator must pass before use.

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
triangle-covered, book extremal theorem with floor(n²/4) edges is classical;
it is not the same model. No claim of first proof or full conjecture resolution.

No registry action is requested; this branch is an isolated preflight package, not a merge target.
