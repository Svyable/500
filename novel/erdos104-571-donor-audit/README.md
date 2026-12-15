# Independent donor audits: Erdős 104 and 571

**No status promotion or priority claim.** The following source inspections are completed; the independent build and axiom scripts are executable audit targets, not completed replay receipts.

## #104

Bloom's target: number of distinct radius-one circles through at least three of n distinct planar points is o(n²). Source: https://www.erdosproblems.com/104.

Receipt: https://isitsolved.com/lean/receipts/e7d95638fb12 (2026-12-13, requested by soyo174-aku). The external receipt reports the three declarations accepted with standard axioms and no native_decide; 7297 project declarations, 334 modules, Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The mirrored project is https://github.com/isitsolved/lean-receipts/tree/010b9a2bc2f78edeb3825e9e8e95a0bff90f78af/receipts/e7d95638fb12-erdos104-lake-solution/project . The source ZIP hash reported by the receipt is 26b4b444a9d756d337c5263dd77e0db7179dc2623e2bfcb317b367c794ddf2c5. Our script replays the pinned Git mirror, not the ZIP bytes.

Source inspection:
- lakefile pins formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- OriginalSolution104.lean imports the actual FormalConjectures.ErdosProblems.«104»; no shadow definition.
- The official file defines unitCircleCount via Set.ncard of Sphere ℝ² with radius 1 and at least 3 incident points of a Finset, possibleUnitCircleCounts using configurations of exact card n, and maxUnitCircleCount as sSup of those counts. The standard geometric double-count makes the count set bounded (at most two unit circles per distinct pair and at least three pairs per qualifying circle); there is no vacuous unbounded-sSup reading.
- Proof104.lean delegates Erdos104.solution to OMA.solution; Solution104.lean delegates OMA.solution to Erdos104.candidate104. The latter changes to Extract.target and uses no_supply with the concrete slice and the sequential/geometric-single-bound route. The independent audit names both solution wrappers, not just candidate104.
- The pinned official theorem is still a placeholder, so its axiom is not permitted in the transitive donor audit. Do not scan all imported challenge files for placeholders as a substitute for a declaration axiom audit.
- No vendoring of the ZIP or Palomar submission; donor authors control registration. The receipt reports a module-system/long-file migration would be needed.

## #571

Bloom's exact single finite bipartite graph statement, all rational alpha in [1,2), two-sided eventual Theta. The actual benchmark file at epoch-research/LeanOpenProblems@77882c437ca1dfefab3b27fa00f1d29788100311, donor Challenge.lean, donor final declaration and current Formal Conjectures statement have matching quantified types. The current FC entry is research solved.
Donor: https://github.com/tadamcz/erdos571/tree/99b6bebd70f9595214790f639feda07eda2f92b9 . Lean 4.28.0, Mathlib v4.28.0, external successful [CI](https://github.com/tadamcz/erdos571/actions/runs/35670040152) including Comparator and build. Credit GPT-6 Astra in the FrontierMath Erdős benchmark, as documented by Tom Adamczewski and Thomas Bloom.

Reusable theorem chain: RootedUpperModels.Model, UniversalHubModels.transform, negative_step, all_models, RootedUpperModels.realization. For a,b positive with a≤b, the transform (a,b)→(a+kb,a+(k+1)b) sends exponent 2-a/b to 1+1/(k+3-alpha). k=0 uses suspension and k>0 two-hub path replacement. The model retains rooted balance, bipartite coloring, connected positive rooted powers and upper estimates. The lower bound uses the rooted finite-field construction. Strong induction on the denominator gives all positive integer pairs a≤b. Example (1,1)→(2,3) with k=1→(2,5) with k=0, producing 1→4/3→8/5.

Scope: extraction and replay only. Other invariants require their own preservation theorem; a graph construction does not automatically transfer extremal estimates to hypergraphs or other notions of copies. No copied donor source, new proof credit, or registry entry.

## Replay

Run bash replay.sh 104 or bash replay.sh 571 on isolated Linux with elan, Git, Python, and for 571 pinned Comparator dependencies Go and Rust. The workflow has separate read-only jobs. For 104 the independent Lean wrappers use the real pinned definition; for 571 the donor's pinned Comparator/NanoDa script is additionally invoked. Check exact head and output before any promotion.
