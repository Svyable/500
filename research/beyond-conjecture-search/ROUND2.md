# Beyond-conjecture search, round 2

**Verdict: NO HIT.** No counterexample and no proof closing an open statement was obtained.

The primary target was Erdős 542, `erdos_542.variants.only_two`. The secondary target was Erdős 128, `erdos_128`, under the source floor convention. Both statements were still open on erdosproblems.com on 2026-12-28. This note does not claim either statement.

## Erdős 542

Formal Conjectures definition, copied from `FormalConjectures/ErdosProblems/542.lean`:

```lean
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b
```

The open variant asks whether a reciprocal sum greater than 1 forces `A = {2,3,5}` or `A = {3,4,5,7,11}`.

### Certified finite exclusion

For each `n` from 2 through 4000, except `n = 5` and `n = 11`, an explicit nonnegative rational weight `w(1),…,w(n)` was stored and rechecked in integer arithmetic. The weights satisfy

```
sum_{k=1}^{floor(n/a)} w(k a) ≥ 1/a    for every a = 2,…,n
```

and `sum_m w(m) ≤ 1`. If `A` is LCM-free, the sets of multiples of distinct members are disjoint, so `sum_{a in A} 1/a ≤ sum_m w(m) ≤ 1`. The floating LP only proposed weights. Acceptance used the stored integers.

An independent verifier, `code/verify_542_dual.py`, rechecked every stored certificate without calling the LP. Both ranges passed:

| Range | Rows | Failures | Largest certified mass |
| --- | --- | --- | --- |
| `2 ≤ n ≤ 2500` | 2499 | 0 | `0.989307957` at `n = 34` |
| `2501 ≤ n ≤ 4000` | 1500 | 0 | `0.983679835` at `n = 2753` |

The two recorded exceptions are the known sets: `{2,3,5}` at `n = 5`, sum `31/30`, and `{3,4,5,7,11}` at `n = 11`, sum `4699/4620`.

A set with reciprocal sum greater than 1 that is LCM-free for some `n` is also LCM-free for `n = max(A)`, because every pairwise LCM already exceeds the original `n`. The certificates therefore exclude every counterexample whose largest element is at most 4000.

This is a finite exclusion. It does not prove the conjecture for larger `n`. Sampled LP optima stayed below 1 through `n = 20000`, including `0.985294667` at `n = 16000`, but a sample is not a certificate for every intervening `n`. No analytic argument here shows that the reciprocal sum is at most 1 for all larger `n`.

An independent exhaustive enumerator found only the two known sets for every `n ≤ 36`. A local search with minimum element at least 7 reached `n = 3362` and found no hit; its best recorded sum was about `0.898`. A constructive search reached `n = 1322` and found no hit; its best sum was about `0.950`. Neither search is exhaustive.

### Prior work, not claimed here

- Chen: for `n > 172509`, the sum is less than `4699/4620`. That bound is still above 1.
- Palomar `PALOMAR-2026-12-24-000191` v2, Nicolas Fernando Martini: Lean proofs of `only_two` for `n ≤ 200` and for `min A ≤ 6`, a Chen threshold sharpened to `n > 11`, and bounds below `1.0065` for large `n`. The entry states that full `only_two` remains open.
- He–Yang, Zenodo `10.5281/zenodo.25392123`: an unrefereed claim of the full classification. A local run of the accompanying checker exited 0 and printed `PASS`, and the same log ends with `No analytic theorem inferred`. That run is not a proof of the analytic lemmas and is not treated as closure.
- Open Formal Conjectures pull request `#8986` claims only `erdos_542.variants.one_add_little_o`, not `only_two`.

## Erdős 128

The source statement asks for every induced subgraph on at least `floor(n/2)` vertices. The current Formal Conjectures declaration uses

```lean
2 * V'.ncard + 1 ≥ Fintype.card V
```

For natural numbers this is exactly `|V'| ≥ floor(n/2)`. Round 1 recorded the opposite reading. The 5-cycle does not refute the written declaration: the independent pair `{0,2}` has size 2, meets the floor threshold, and induces no edge. The double-check is in `research/fc-erdos128-misformalization/`.

Induced edge counts are monotone, so it is enough to constrain sets of size exactly `floor(n/2)`. A counterexample must be triangle-free and give every such set at least `floor(n^2/50)+1` edges.

`nauty-geng -t` generated every triangle-free graph on `n` vertices, and `code/check_128_geng.c` tested the half-set condition. The generated counts match OEIS A006785.

| n | Triangle-free graphs | Counterexamples |
| --- | --- | --- |
| 5 | 14 | 0 |
| 6 | 38 | 0 |
| 7 | 107 | 0 |
| 8 | 410 | 0 |
| 9 | 1897 | 0 |
| 10 | 12172 | 0 |
| 11 | 105071 | 0 |
| 12 | 1262180 | 0 |
| 13 | 20797002 | 0 |
| 14 | 467871369 | 0 |

`code/check_128_indep.c` repeated the `n = 12`, `n = 13` and `n = 14` scans with a separate decoder and edge counter, and again found no candidate. A Python recheck of all `1262180` graphs on 12 vertices also found none. `n = 15` has `14232552452` triangle-free graphs and was not scanned.

A Cadical encoding decided `n = 11` UNSAT and reached an 8,000,000-conflict budget on `n = 12` without a decision. The exhaustive generation supersedes that budget. A Kissat encoder written in this round accepted the empty graph on `n = 11` and was discarded.

No counterexample was found. A finite range of orders does not prove the conjecture.

Open Formal Conjectures pull request `#11084` adds solved variants of Erdős 128 and leaves `erdos_128` open.

## What remains

- 542: every `n ≥ 4001` is unchecked by these certificates, and the published upper bounds remain above 1.
- 128: every order `n ≥ 15` is unchecked by this exhaustive scan.
