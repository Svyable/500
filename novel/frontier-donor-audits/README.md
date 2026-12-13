# Independent donor replay: Erdős 104 and 571

Status at creation: external receipts inspected, semantic endpoint alignment, independent Svyable CI pending. No priority claim, no donor code vendored, no registry or upstream submission. Both wrappers are uncompiled at creation. External verification is not our verification.

## 104 — unit circles

- Original statement: https://www.erdosproblems.com/104
- Credit: soyo174-aku / OpenAI Dot, receipt https://isitsolved.com/lean/receipts/e7d95638fb12 (2026-12-13).
- Source ZIP SHA256: 26b4b444a9d756d337c5263dd77e0db7179dc2623e2bfcb317b367c794ddf2c5.
- Public mirror pin: isitsolved/lean-receipts@010b9a2bc2f78edeb3825e9e8e95a0bff90f78af, receipts/e7d95638fb12-erdos104-lake-solution/project.
- Lean v4.33.1; FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
- FC's unitCircleCount counts spheres of radius 1 with at least three distinct points in a Finset of Euclidean plane points; possibleUnitCircleCounts is the set of counts from cardinality-n configurations, maxUnitCircleCount its natural-number supremum. The donor imports that definition from FC, so Exact104 uses the identical constant. Finite-count boundedness / non-vacuity is a separate semantic sanity check, not established here independently.
- Proof104 imports Solution104; Erdos104.solution invokes OMA.solution, which invokes OriginalSolution104's candidate104. Its visible body is a contradiction via M2.sequential, M2.geometric_single_bound and Erdos104C4.Bridge.Dial.Final.no_supply with UnitCircleNetwork.T4.QE.Concrete.slice. Audit the actual endpoint, not the upstream placeholder.
- Receipt: 334 modules / 7297 declarations, no nonstandard endpoint axioms; 555 source files without module header, Fixed104.lean 29933 lines. Not Palomar-ready; no author-authorized submission.
- Independent gate: hash ZIP, compare Lean sources and Lake files to pinned mirror, clean build Proof104, check both solution declarations and wrapper, enforce only the three standard axioms.

## 571 — rational Turán exponents

- Original statement: https://www.erdosproblems.com/571
- Credit: GPT-6 Astra (FrontierMath Erdős), packaged by Tom Adamczewski; benchmark reviewed by Thomas F. Bloom.
- Source: https://github.com/tadamcz/erdos571/tree/99b6bebd70f9595214790f639feda07eda2f92b9 (Apache-2.0); benchmark statement at epoch-research/LeanOpenProblems@77882c437ca1dfefab3b27fa00f1d29788100311, apn/data/erdos_autoformalized/Isolated/Erdos571.erdos_571.lean (MIT).
- Lean v4.28.0; Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
- Donor exact-head CI https://github.com/tadamcz/erdos571/actions/runs/35670040152: build and Comparator/NanoDa success; log of job 106564234898 says NanoDa accepts solution. Separate external independent audit: https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0571/claims/2026_09_03_adamczewski. This is already externally credited, not an open priority target.
- Exact challenge type is identical to benchmark: for all rational 1 <= alpha < 2, a single finite bipartite simple graph on Fin q, with two-sided asymptotic growth in n. It is not a family of forbidden graphs, an induced copy condition, or a one-sided bound.
- Donor construction: write alpha = 2-a/b with 0<a<=b. UniversalHubModels.all_models constructs rooted Model a b by strong induction on b. The transform (a,b) -> (a+k*b,a+(k+1)*b) combines suspension (k=0) with two-hub path replacement (k>0). For a target (A,B) with A<B, set p=B-A; find k,r with 0<=r<p and B+r=(k+2)*p. The predecessor (p-r,p) has smaller denominator; transform recovers (A,B). Realization then combines upper-bound closure and balanced rooted-power lower bounds into a single forbidden graph. The arithmetic generation is reusable, but the graph-model closure must be proven afresh for any clone.
- Exact571 re-exports the theorem and the rooted-model interface; no independent novel graph construction is claimed. CI compares the pinned benchmark statement text, builds Solution and verifies endpoint axioms, then runs the donor's pinned Comparator toolchain separately (statement-only Challenge has a deliberate placeholder).
- Palomar port would need a modern toolchain/module split and author approval; no submission.

## Gates

A green independent exact-head replay, logs for the named endpoint, and standard axioms are required before changing this audit status. An external receipt or a successful general repository check does not suffice.
