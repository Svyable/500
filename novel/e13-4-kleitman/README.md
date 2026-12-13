# e(13,4) = 7936 — Erdős–Kleitman smallest open case

**Statement (frozen).** `e(n,s)` is the maximum size of a family
`F ⊆ 2^[n]` with no `s` pairwise disjoint members. Claim:
`e(13,4) = 7936`. This is the first case beyond Kupavskii–Sokolov's
complete solution for `n ≤ 3s` (arXiv:2511.21628, Nov 2025; here
`3s = 12 < 13`) and outside Chi–Kupavskii–Sokolov–Wang's large-`s`
solution (arXiv:2612.09792, Dec 6 2026; `n = 3s+1`, `m = 3`, `c = 1`).
The Chi–Wang candidate formula predicts the value below; no prior
source stating `e(13,4)` was found in the Dec 13 2026 search.

**Construction (lower bound).** `P = {E ⊆ [13] : |E| + |E ∩ {0,1}| ≥ 4}`,
the `P(m,s,ℓ)` weighted family (`m=3, s=4, ℓ=3`). `|P| = 7936`
(layer counts `0,0,1,121,715,1287,1716,1716,1287,715,286,78,13,1`).
No 4-matching: weights `w(0)=w(1)=2`, `w(i)=1` else give every member
weight `≥4` and total ground weight `15 < 16`. The neighbouring
candidates `H^0, H^1` have `7924`; `H^2, H^3` have `7897, 7870`.

**Upper bound (certificate).** Standard shifting + upward closure:
some extremal family is shifted, upward-closed, and empty-free
(empty set swapped for a missing singleton if needed). Only masks of
size `≤4` are nontrivial: there are `1093` of them and `7099` masks
of size `≥5`, so it suffices to show at most `837` small masks are
present (`837 + 7099 = 7936`, and `P` attains `837`).

`cert.json` is an exact integer LP-dual certificate (`D = 10^6`,
957 rows) proving that bound from valid inequalities for shifted
upward families:

| row kind | count | inequality | why valid |
|---|---|---|---|
| `mono_shift` | 59 | `x_m ≤ x_{m'}` | `m'` is a one-step shift-down of `m` |
| `pair` | 224 | `x_A + x_B ≤ 1` | 3 disjoint sets componentwise `≤ A` avoid `B`; with `B` they would be a 4-matching |
| `triple` | 55 | `x_A + x_B + x_C ≤ 2` | 2 disjoint sets componentwise `≤ A` avoid disjoint `B, C` |
| `quad` | 154 | sum of 4 disjoint `≤ 3` | definition |
| `upper` | 465 | `x_m ≤ 1` | trivial |

Weighted sum: every small mask gets coefficient `≥ D`, total RHS
`837000286 < 838·D`, hence small count `≤ 837`. The pair/triple
inequalities are the non-uniform analogue of Bence-Muk's pair
inequalities for the Erdős matching conjecture (arXiv:2612.17085);
without them the LP bound is `840.5`, with pair+quad only `840.5`,
adding triples closes to exactly `837.0`.

**Verification.** `python3 check_e13.py` and `python3 -O check_e13.py`
re-derive every row's validity (witness construction included),
coefficients, RHS, construction size/weight, and reject mutated
certificates (falsifiers). Exact integer arithmetic throughout; the
float LP that found the dual is not part of the proof.

**Label.** Candidate-novel exact value, computational certificate +
standard shifting. Lean (`E13.lean`, core only): `shifted_bound`
(every shifted no-4-matching family ≤ 7936) and construction
`P_length`/`P_no4` unconditional; full `e(13,4)=7936` conditional on
`CompressionHypothesis` (shifting existence), isolated exactly.
Do not cite as unconditional Lean proof until compression is
discharged in Lean; mathematically compression is the standard
shifting theorem.
