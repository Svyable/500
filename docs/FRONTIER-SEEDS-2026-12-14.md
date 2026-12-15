# Proof Atlas attack seeds — Dec 14 Chicago

Independent first shots. The [crosswalk](ATLAS-CROSSWALK.md) fixes the edition and separates the exact questions from our narrower work. Claim a lane and use its own worktree. Every result must say whether it resolves the exact catalogue statement, settles only a variant, or fails just one route.

## 1. Exact diagonal Ramsey number R(5,5) — current #498

**Best short route to a full value.** The [published upper bound](https://arxiv.org/abs/2409.15709) is 46. A red/blue coloring of K45 with no monochromatic K5 would prove equality; a K44 coloring alone would not. Pin the published upper proof; a full Lean closure also needs that upper endpoint checked in Lean, not just stated as a premise.

**First assignment:** search 45 vertices in 15 orbits of a free cyclic action of order 3, not a single long orbit. Keep one Boolean for each orbit's internal triangle and three edge-difference colors for each pair of orbits (330 bits). At each representative the red degree is `2 z_i + sum(j != i, d in F_3) e_ijd` and lies in [20,24] by the known (R(4,5)=25). Check a found coloring on every 5-subset in Lean. For the reverse lane, rederive the neighborhood-gluing coverage for 45 from Angeltveit–McKay before issuing any unrestricted UNSAT claim; the degree-21 specialization at 46 does not transport automatically.

**Night-one kill tests:** `node scripts/check-ramsey498-circulant.mjs` finds a positive control at 41 and rejects the distance-invariant class at 42 through 45, not the unrestricted problem. This saves repeating the circulant search. The [Ramsey packing onset PR #148](https://github.com/Svyable/500/pull/148) is an unrelated statement.

## 2. Trifference — current #378, former #399

**Exact win:** determine the asymptotic rate `limsup log₂ T(n)/n`; a new finite code or improved finite leading constant is not full closure. Credit [Bhandari–Khetan](https://arxiv.org/abs/2611.33212). Verify any reported newer exponential claim from its primary source before choosing a record threshold. Do not duplicate [the four-plane length-11 closure](https://github.com/Svyable/500/pull/152) or [the parallel-coset criterion](https://github.com/Svyable/500/pull/150).

**Seed:** allow cross-block separation in a 4+4+3 split. Do not require each projected alphabet to be trifferent on its own. Search for a 37-word construction carrying actual cross-block witnesses, then test whether its operation preserves a rate under iteration (ordinary Cartesian products need not be trifferent).

**New written kill test:** independent trifference in all three projected alphabets caps their sizes at 9, 9, 6. At length 2 a valid bipartite graph has no three-edge path, hence is a star forest with at most 4 edges; repeatedly delete a symbol in a chosen coordinate, project, and add the three counts to get T(3)≤6 and T(4)≤9. The surviving code injects when at least three words survive, since an erased-coordinate duplicate plus a third word would be unseparated. Encode the projected words as a tripartite hypergraph. Peel any word with a private block symbol; the remaining hypergraph is linear since two words agreeing in two blocks have private third symbols. It has no extra triangle in its pair graph: three distinct hyperedges making an extra triangle differ on at most two symbols in each class. Thus, for any remaining edge between vertices i,j in the first two classes, their neighbor sets in the third class meet only at the edge's third vertex, so (d_i+d_j≤c+1). Sum this over edges and use Cauchy–Schwarz to get (E≤(c+1)ab/(a+b)≤(c+1)(a+b)/4). With a,b,c remaining symbol counts, at most (24-a-b-c) words were peeled. Maximizing the resulting upper bound with (a+b≤18,c≤6) gives 31.5, hence **at most 31 words** (empty core is immediate). The fixed aligned route cannot reach 37. This is written and arithmetic-checked, not Lean.

## 3. Online bipartite matching under random arrivals — current #499

**Exact win:** determine the supremum competitive ratio for fixed finite graphs, uniform arrival order and no knowledge of unrevealed neighborhoods. [Published upper bound](https://arxiv.org/abs/2504.14251): `1 − exp(1 − e) ≈ 0.82062`. [Known-law Poisson bound](https://arxiv.org/abs/2610.19866) is not a lower bound in the catalogue's permutation model.

**First assignment:** implement a finite rational Bellman/Yao certificate. Sample one fixed hidden graph before sampling the independent uniform permutation; the policy state sees revealed neighborhoods and matched slots, not the graph. Search hidden sparse flexible neighborhoods layered by arrival type for a rigorously harder prior; only advance it if the computed optimum beats the best upper. On the lower side, locate where the Poisson proof actually spends foreknowledge and replace that step without giving the policy an oracle.

**Controls:** on three offline slots, take one universal arrival and two singletons uniformly assigned to distinct hidden labels. If the universal vertex arrives first, second or third, optimal expected losses are 2/3, 1/2 and 0, so exact minimax ratio is 47/54. This is a checker control, not a frontier upper bound. Naïve Poisson transfer fails even without strategic ambiguity: one fixed singleton per slot gives offline optimum n, while independent Pois(1) repetitions give expected offline optimum (`(1 − e^-1)n`). Keep the offline normalization and both expectation layers explicit.

## 4. Mixed-prime tiling — preserve the exact boundary, not a duplicate parent attack

[#149](https://github.com/Svyable/500/pull/149) classifies universal prescribed-least-period anchor compatibility by prime-power tile size. A useful genuinely separate seed is an exact **least-period spectra** criterion for multiple mixed-prime tiles: for prescribed P, formulate the indicator-vector system with convolution equal to one for each tile, and require no invariance under translation by P/p for any prime p|P. The weaker Fourier support condition alone is insufficient unless the indicator condition is retained. Try to characterize the smallest obstruction in mixed Fourier orders, not just enumerate more examples.

Positive control: in the six-point #149 example each tile represents every residue modulo 6. Direct enumeration over all (6^7=279936) transversals for the anchor modulo 42 yields 4368 and 378 least-42 anchor witnesses, zero for the triple, and six common least-6 witnesses. The divisibility spectra within 42 are `{2,3,6,14,21,42}`, `{2,3,6,21,42}`, `{2,3,6,14,42}`; all three satisfy T2. The [official parent](https://www.proofatlas.ai/open-problems/) is T2 and its [external proof replay already passed through #19](https://github.com/Svyable/500/pull/19), not our proof priority. For related prior art compare [individual period spectra](https://arxiv.org/abs/2611.22849) and [common complements under a weaker hypothesis](https://arxiv.org/abs/2612.15147), not just title matches.

## Landing rule

No change to catalogue or proof-status labels from these seeds. Land a claimed closure only when the exact statement is pinned, Lean builds with zero admissions/native evaluation, allowed transitive axioms, exact-head CI and independent replay. Distinguish a donor-dependent certification from mathematical authorship. One exact witness or checked proof can change a verdict; a solver timeout cannot.
