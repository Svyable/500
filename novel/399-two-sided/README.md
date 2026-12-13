# Atlas #399 — two-sided lift and exchange attack (13 Dec 2026)

**Status: computational, conditional upper result; candidate Lean core not replayed. No claim of a new global finite or asymptotic bound.**

Prior lane: [PR #4](https://github.com/Svyable/500/pull/4), including the 31-word code from Agentic Information Theory (7 Dec 2026) and moment constraints conditional on Kurz's small-code classification. Literature frontier: Bhandari–Khetan [arXiv:2611.33212](https://arxiv.org/abs/2611.33212), lower base 1.162579, upper polynomial saving n^(-1/2) at base 3/2. The present search is finite, not a replacement for the asymptotic proof.

## Upper: exact necessary lifting conditions

For hypothetical size 40 at length 10, assume the moment lane's equality-case pair tables: each column has two light symbols with counts 13 and a heavy symbol with count 14; pair tables are ((4,4,5),(4,4,5),(5,5,4)) after normalization. The 40 binary heavy masks have 20 weight-three and 20 weight-four masks, coordinate counts 14 and pair counts 4. Every triple must have a singleton-heavy coordinate. An explicit 40-mask family in TrifferenceLift.lean satisfies all of these relaxed constraints, hence they alone cannot refute size 40.

At every triple with exactly one singleton-heavy coordinate, the two light words must receive opposite light labels there. These edges form a graph for each column. Enumerate its proper two-colorings (one component orientation fixed modulo global light swap). For a chosen light-1 mask L_i, enforce |L_i|=13, |L_i intersect H_j|=5 for every j != i. Pair tables then require |L_i intersect L_j|=4. These equalities are invariant under swapping either column's light labels, so quotienting by column flips is sound. The DFS exhausts color assignments compatible with those necessary conditions; it does NOT assert actual trifference of survivors with multiple singleton positions.

Restrict the multiset of masks to invariance under the coordinate 10-cycle. Multiplicity <=2 is necessary because three identical supports have no singleton. Each multiset is a union of full cyclic orbits with constant multiplicity along each orbit, so enumeration of 20 masks of each weight is complete under this restriction. Rotations make column-0 tests representative. There are 12 weight-three and 22 weight-four orbits; 78 and 271 orbit-multiset choices of total size 20 respectively.

| Stage | Two distinct full orbits of each weight | All cyclic multisets |
|---|---:|---:|
| Pair moments | 165 | 191 |
| Singleton coverage | 60 | 64 |
| Bipartite forced graphs | 36 | 40 |
| Column marginal feasibility | 8 | 12 |
| Simultaneous pair table feasibility | 0 | 4 |

All four remaining multiset designs are double copies of 20 distinct supports. They are not ternary codes as yet. Distinct-full-orbit cyclic case is ruled out computationally under the inherited pair-table hypotheses; no assertion about arbitrary asymmetric supports.

Next flip: enforce every triple's disjunction of light-symbol inequalities for the four doubled-support families. Then remove cyclicity, using the support moment constraints and the light-label clauses jointly.

## Lower: exact bounded exchange audit

For the pinned seed S of 31 words, consider a trifferent code D with |D|>=32 and |S intersect D|>=25. Let R=S\D and k=|R|<=6. Each external word z in D\S defines a graph on S, with edge uv when (z,u,v) has no rainbow. R must cover every edge. Enumerate all 59049 ternary words (excluding S); any k-vertex cover covers at most 30k edges. Branch on endpoints of an uncovered edge, and enumerate every size-k superset of the covers. Each candidate pool contains exactly the outside words trifferent with all pairs of S\R. Search for k+1 outside words, verifying triples of two new/one retained and all-new triples. Retained triples are already valid. If larger D existed, a k+1 subset would also work.

| k | eligible external words | nonempty pools | largest pool | pools with >k candidates |
|---:|---:|---:|---:|---:|
|0|0|0|0|0|
|1|0|0|0|0|
|2|32|27|4|6|
|3|100|723|10|118|
|4|408|9383|20|762|
|5|978|78051|26|10203|
|6|2470|462553|54|71757|

All six exchange radii plus zero failed to enlarge S. Hence every larger code differs from this seed by at least seven original deletions. This is an exact computational local exclusion, not a global bound on T(10). The inherited code itself is checked before the exchange search. Novelty of the local exclusion is not independently established.

## Replay

Run:
```sh
python3 cyclic_lift.py
c++ -O3 -std=c++17 local_exchange.cpp -o /tmp/triff_exchange
/tmp/triff_exchange
elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true TrifferenceLift.lean
```

The two search algorithms were locally run, yielding the tables above; the committed sources add explicit expected-count guards. Lean executable was unavailable locally, so the candidate Lean file (coordinate-level lemmas and explicit support witness, not either exhaustive search) has not passed a kernel or axiom audit. Do not label this PURE or submit to Palomar/FC until replay, exact-head CI, and closure. No priority claim.
