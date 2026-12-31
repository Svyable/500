# Beyond-conjecture triage — 2026-12-28

Read-only clone of `google-deepmind/formal-conjectures` at `eaef116` (`feat(ErdosProblems): link proofs of 389, 396 and 727 (#11083)`). Open Erdős statements were those whose attribute contains `research open`: 881 declarations across 544 problem files. Status below was checked on `erdosproblems.com` on 2026-12-28. Problems already owned by other lanes (460, 514, 650, 1115, 1168, 1218) were excluded, as were problems already heavily claimed in `Svyable/500`.

Success for this lane is only a counterexample to a long-standing open conjecture, or a proof strictly stronger than the open statement. Finite checks that stop short of that are recorded as negative search.

## Ranked candidates

| Rank | Problem | FC declaration | Why it is attackable | Status on 2026-12-28 |
| --- | --- | --- | --- | --- |
| 1 | Erdős 686, the square 4 | `FormalConjectures/ErdosProblems/686.lean`, `erdos_686.variants.four` | One explicit `(k,n,m)` closes the open variant. Non-squares are already solved in the FC file; 4 is the smallest remaining square. A proof that no representation exists would refute the parent question `erdos_686`. | Open. Forum records rule out `k ≤ 4`, and comment-level claims for some larger even `k`. No accepted proof that 4 is representable or impossible. |
| 2 | Erdős 542, only two sequences | `FormalConjectures/ErdosProblems/542.lean`, `erdos_542.variants.only_two` | One LCM-closed set with reciprocal sum `> 1`, other than `{2,3,5}` and `{3,4,5,7,11}`, refutes the 1998 conjecture. Chen's bound leaves only `n ≤ 172509` able to beat the second witness, and a sum `> 1` is a still smaller target. | Open. An open FC PR claims only the separate `1+o(1)` variant. |
| 3 | Erdős 151 | `FormalConjectures/ErdosProblems/151.lean`, `erdos_151` | One graph with clique-transversal number larger than `n - H(n)` refutes the conjecture. Erdős called it perhaps completely wrongheaded. | Open. Forum claims a proof for `n ≤ 39` and a computational check for `n ≤ 46`; those claims are not treated as settled here. `R(3,10)` is still only known to lie in `{40,41}` in the April 2026 Radziszewski survey, so `H(n)` is not assumed for `n ≥ 40`. |
| 4 | Erdős 883, part (i) | `FormalConjectures/ErdosProblems/883.lean`, `erdos_883.parts.i` | One set `A ⊆ {1,…,n}` above the threshold, missing some odd cycle length `≤ n/3+1`, refutes the statement. | Still listed open on the problem page (edited 2026-12-21). An open FC PR claims a Lean proof; that claim is unverified here, so a counterexample search remains meaningful. |
| 5 | Erdős 128 | `FormalConjectures/ErdosProblems/128.lean`, `erdos_128` | One triangle-free graph whose every half-set has more than `n²/50` edges refutes the conjecture. The constant 50 is tight for `C₅` blow-ups, so a counterexample must beat that tightness. | Open (page edited 2026-12-20). The `1/39` variant is marked solved in FC; that is a weaker hypothesis, not the open `1/50` statement. |

## Dropped after the status check

- Erdős 488: the problem page records a disproof.
- Erdős 81: the page records a claimed proof of a sharp form; not used as a target.
- Erdős 308: the page records a claimed formal proof that representable integers form an initial interval; the remaining question is the exact first failure, not a clean finite refutation of an open yes/no statement.
- Erdős 963 part (i): marked solved. Part (ii), `f(n) ≥ ⌊log₂ n⌋`, remains open, but a counterexample is a set of reals and the asymptotic is already claimed.
- Erdős 967 finite cases, including `{2,3,5}`: still open, but a non-vanishing proof is tied to four-exponentials / Schanuel-type input, and a numerical zero would need a certified enclosure. Held behind the five searches above.
- Erdős 23, 64: still open, but already present in this repository's claimed-work scan, and both have been searched far past the range available here.

## Attack plan

Search, in parallel: representations of 4 for Erdős 686; LCM-free sets with reciprocal sum `> 1` for Erdős 542; graphs with large clique transversals for Erdős 151; threshold sets missing a long odd cycle for Erdős 883; triangle-free graphs satisfying the half-set density for Erdős 128. Every exhausted range is written to a receipt. A hit is promoted only after an exact independent check.

## Outcome

No hit. The exhausted ranges and the incomplete ranges are recorded in [`beyond-conjecture-search/README.md`](beyond-conjecture-search/README.md). None of the five open statements was closed or refuted.
