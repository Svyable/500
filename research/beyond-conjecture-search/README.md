# Beyond-conjecture search — negative report

**Verdict: NO HIT.** No counterexample and no stronger theorem was obtained for the open statements attacked on 2026-12-28.

Round 2 is recorded in [`ROUND2.md`](ROUND2.md). It extends the 542 exclusion by packing-dual certificates through `n = 4000`, and it exhausts triangle-free graphs through order 14 for the floor form of Erdős 128. Round 2 also corrects the paragraph below: the written Formal Conjectures inequality `2 * |V'| + 1 ≥ n` is the floor threshold, and the 5-cycle does not refute that written statement.

This is a negative search report. Finite ranges that found nothing do not settle any of the parent problems.

Formal-conjectures was cloned read-only at `eaef116`. Status pages were read on 2026-12-28. The triage is in [`../beyond-conjecture-triage-2026-12-28.md`](../beyond-conjecture-triage-2026-12-28.md).

## What was searched

### Erdős 686 — representation of 4, 25 and 49

Target declarations: `FormalConjectures/ErdosProblems/686.lean`, `erdos_686.variants.four`, `erdos_686.variants.twenty_five`, and the parent `erdos_686`.

The search asks for `k ≥ 2`, `n ≥ 0`, `m ≥ n+k` with

```
N * (n+1)⋯(n+k) = (m+1)⋯(m+k).
```

Positive controls recovered known representations, including `9 = (26·27·28)/(12·13·14)`, `16 = (14·15·16)/(5·6·7)`, and the forum witness `32 = (1920·1921)/(339·340)`.

| N | Range exhausted | Hits | Runtime |
| --- | --- | --- | --- |
| 4 | every `k` from 2 through 80, every `n` from 0 through 2,000,000 | none | 151.961 s |
| 25 | every `k` from 2 through 60, every `n` from 0 through 1,000,000 | none | 47.715 s |
| 49 | every `k` from 2 through 40, every `n` from 0 through 400,000 | none | 11.524 s |

No representation of 4, 25 or 49 was found in those ranges. This does not prove that none exists. The problem page still lists the question as open, and the forum records only partial fixed-`k` exclusions.

### Erdős 542 — only two LCM-free sequences with reciprocal sum greater than 1

Target: `FormalConjectures/ErdosProblems/542.lean`, `erdos_542.variants.only_two`.

Exact branch-and-bound enumerated every LCM-free subset of `{1,…,n}` for every `n` from 2 through 93. The run timed out during `n = 94` after 1500.04 s, so `n = 94` is incomplete. The only sets with reciprocal sum `> 1` were `{2,3,5}` at `n = 5` and `{3,4,5,7,11}` at `n = 11`. An independent reimplementation confirmed the same hit list for every `n ≤ 40`.

The `best_sum` fields in `receipts/542-exact.json` are not true maxima: the search pruned branches that could not exceed 1. That prune is sound for the sum-`> 1` hit list and unsound for the maximum.

A separate randomized greedy search, 30 trials per `n`, reached `n = 1782` in 600.772 s and found no further set with sum `> 1`. That search is not exhaustive. Chen's theorem still leaves a possible sum in `(1, 1.017)` for large `n`, so the conjecture remains open.

### Erdős 151 — clique transversals

Target: `FormalConjectures/ErdosProblems/151.lean`, `erdos_151`.

`H(n)` was computed from the definition by SAT for `6 ≤ n ≤ 13`:

| n | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| H(n) | 3 | 3 | 3 | 4 | 4 | 4 | 4 | 4 |

These values match the known Ramsey numbers `R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`. The computation of `H(14)` did not finish and is not claimed.

Local search on those orders found no graph with clique-transversal number larger than `n - H(n)`. The search is not exhaustive. Forum claims of a proof for `n ≤ 39` and a check for `n ≤ 46` were not re-verified here.

### Erdős 883, part (i)

Target: `FormalConjectures/ErdosProblems/883.lean`, `erdos_883.parts.i`.

The problem page still listed the statement as open on 2026-12-21. An open formal-conjectures pull request claims a Lean proof; that claim was not checked here.

For each `n` from 6 through 23, the search checked every one-element extension of the extremal set of multiples of 2 or 3, a capped family of two-for-one swaps, and 200 random sets of size one above the threshold. No set above the threshold missed a required odd cycle. From `n = 24` through `n = 30` the cycle checker hit the per-order time limit, so those orders are incomplete. This is a structured sample, not an exhaustive subset enumeration.

### Erdős 128

Target declaration: `FormalConjectures/ErdosProblems/128.lean`, `erdos_128`.

The source statement on erdosproblems.com uses induced subgraphs on at least `⌊n/2⌋` vertices. The written FC declaration uses `2 * |V'| + 1 ≥ n`. For natural numbers that inequality is `|V'| ≥ ⌊n/2⌋`, the same floor threshold. The ceiling reading recorded in the first draft of this paragraph was wrong.

The 5-cycle does not refute the written FC declaration. The independent pair `{0,2}` has size 2, meets `2 * 2 + 1 ≥ 5`, and induces no edge, so the hypothesis fails. The 5-cycle would refute a different ceiling statement, whose threshold on five vertices is 3. That ceiling statement is not the inequality currently written in the Formal Conjectures file. See `research/fc-erdos128-misformalization/`.

Under the source floor convention, CaDiCaL found no triangle-free counterexample for every `n` from 5 through 11. For `n = 12` and `n = 13` the solver reached a budget of 2,000,000 conflicts without a decision. `n = 14` was started and stopped before a decision. The `C₅` blow-up controls match the known tightness: the equal blow-up on 10 vertices has a 5-set with only 2 edges, and `100/50 = 2`, so the strict inequality fails.

### Erdős 967 — finite nonvanishing, held as a secondary check

Target: `FormalConjectures/ErdosProblems/967.lean`, `erdos_967.variants.two_three_five`.

A grid of 400,000 steps on each sign, out to `|t| ≤ 200000`, found no zero. The smallest refined modulus for `{2,3,5}` was about `1.32·10⁻⁴` near `t = 142411`. A positive floating-point minimum is not a nonvanishing proof. Any finite set whose reciprocal sum is strictly less than 1 is nonvanishing by the triangle inequality; that elementary case is weaker than the open finite statement and is not claimed as a result.

## Why the candidates resisted

- 686 is an infinite Diophantine family. A bounded search can find a representation and cannot prove that 4 is impossible.
- 542 is settled by the search only through `n = 93`. The open range includes every larger `n`, and the known upper bound stays above 1.
- 151 local search is far smaller than the graph space, and `H(n)` itself depends on Ramsey numbers that are not all known once `n ≥ 40`.
- 883 and 128 become expensive exactly where a counterexample would have to be checked exhaustively. The completed orders produced no witness.
- 967 nonvanishing for `{2,3,5}` is a statement about every real `t`, and the near-minimum found here is consistent with both vanishing at some unsearched `t` and never vanishing.

## Receipts

Search code is in `code/`. Machine receipts are in `receipts/`.
