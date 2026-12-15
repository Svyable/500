# e(14,4) = 15992 — Erdős–Kleitman, next case after e(13,4)

**Statement (frozen).** `e(n,s)` is the maximum size of a family
`F ⊆ 2^[n]` with no `s` pairwise disjoint members. Claim:
`e(14,4) = 15992`.

**Prior art.** [Frankl–Kupavskii, Theorem 1](https://arxiv.org/html/1701.04107v2#S1.Thmtheorem1)
already proves this value, with the same attaining family. Their formula for
`n = sm+s−2` at `s=4, m=3` gives
`binom(13,2) + ∑_{k=4}^{14} binom(14,k) = 78 + 15914 = 15992`.
The proof here is a Lean formalization by an exact finite certificate, not a new exact value.

**Construction (lower bound).** `P = {E ⊆ [14] : |E| + |E ∩ {0}| ≥ 4}`,
the `P(m,s,ℓ)` weighted family (`m=3, s=4, ℓ=2`). `|P| = 15992`
(layer counts `0,0,0,78,1001,2002,3003,3432,3003,2002,1001,364,91,14,1`).
No 4-matching: weights `w(0)=2`, `w(i)=1` else give every member
weight `≥4` and total ground weight `15 < 16`.

Boundary neighbours (checked in `check_e14.py`): the size-only family
`{|E| ≥ 4}` has `15914 < 15992`. The naive clone of the e13
construction, two special points `{E : |E| + |E ∩ {0,1}| ≥ 4}`, has
`16059` members but ground weight `16` and **does** contain a
4-matching, e.g. `{0,2,3}, {1,4,5}, {6,7,8,9}, {10,11,12,13}` — this two-special construction is not extremal.

**Upper bound (certificate).** By (i,j)-compression some extremal
family is shifted; upward closure is *not* needed. Only masks of
size `≤4` are nontrivial: there are `1471` of them and `14913` masks
of size `≥5`, so it suffices to show at most `1079` small masks are
present (`1079 + 14913 = 15992`, and `P` attains `1079` small masks).

`cert.json` is an exact integer LP-dual certificate (`D = 1000`,
1404 rows) proving that bound from valid inequalities for shifted
families:

| row kind | count | inequality | why valid |
|---|---|---|---|
| `mono_shift` | 372 | `x_m ≤ x_{m'}` | `m'` is a one-step shift-down of `m` |
| `pair` | 208 | `x_A + x_B ≤ 1` | 3 disjoint sets componentwise `≤ A` avoid `B`; with `B` they would be a 4-matching |
| `triple` | 271 | `x_A + x_B + x_C ≤ 2` | 2 disjoint sets componentwise `≤ A` avoid disjoint `B, C` |
| `upper` | 553 | `x_m ≤ 1` | trivial |

Weighted sum: every small mask gets coefficient `≥ D` (minimum
exactly `1000`), total RHS `1079018 < 1080·D`, hence small count
`≤ 1079`. The LP is exactly tight: mono+pair rows alone give `1190`
(gap `111`); canonical triple rows close it to `1079`. No quad rows
and no upward-closure rows are needed (shifted-only, as at e13 where
triples likewise closed the last gap).

**Verification.**
- `python3 check_e14.py` and `python3 -O check_e14.py`: re-derive
  every row's validity (witness construction included), coefficients,
  RHS, construction size/layers/weight, the 2-special falsifier, and
  reject mutated certificates. Exact integer arithmetic throughout;
  the float LP that found the dual is not part of the proof.
- `python3 pack_cert.py` (and `-O`): recomputes witness shift paths,
  packs the rows base-`2^14` in 50-row chunks, and checks the literals
  in `E14.lean` match `cert.json` exactly.
- Lean (`E14.lean`, core only, no Mathlib) **unconditional**:
  `shifted_bound` (every shifted no-4-matching family `≤ 15992`;
  kernel-`decide` certificate check phrased with shared row/tree
  arguments, chunked packing, and a table popcount so it fits in
  memory — the naive clone of the e13 check OOMs at `n=14`), construction
  `P_length`/`P_no4`, and `compression_exists` ((i,j)-compression +
  weight strong induction: every no-4-matching family has a shifted
  one of the same size) compose to `E14.e14 : e(14,4) = 15992`.
  Zero sorry/admit/native_decide, standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`).
  Proof structure cloned from `novel/e13-4-kleitman/E13.lean`
  (PR #34); certificate and constants re-derived and kernel-checked
  here — the clone inherits the plan, not the status.

**Scope.** Unconditional Lean proof of a previously known value. The
theorem establishes the optimum and an attaining family, not the
classification of all maximizers. No Palomar/upstream submission.
