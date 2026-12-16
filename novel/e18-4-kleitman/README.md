# e(18,4) = 258776 — Erdős–Kleitman, m=4, ℓ=2 case

**Statement (frozen).** `e(n,s)` is the maximum size of a family
`F ⊆ 2^[n]` with no `s` pairwise disjoint members. Claim:
`e(18,4) = 258776`. Here `n = 18 = 4·4 + 2` (`m = 4`, `s = 4`,
`c = 2`, `ℓ = 2`).

**Label: classical value, Lean certificate.** `n ≡ 2 (mod 4)`, `s = 4`
is the Frankl–Kupavskii residue class (arXiv:1701.04107). Their
formula at `m = 4` gives
`binom(17,3) + ∑_{k=5}^{18} binom(18,k) = 680 + 258096 = 258776`,
with the same attaining family. No novelty claim for the value.
The contribution here is (i) an unconditional Lean proof by exact
finite certificate, cloned in plan — never in status — from
`novel/e17-4-kleitman/`, and (ii) the general-`m` structural bridge
and exact promotion test in `GENERAL-M.md`. No Palomar/upstream/
Postprint/arXiv submission.

**Construction (lower bound).** `P = {E ⊆ [18] : |E| + |E ∩ {0}| ≥ 5}`,
the `P(m,s,ℓ)` weighted family (`m=4, s=4, ℓ=2`). `|P| = 258776`
(layer counts `0,0,0,0,680,8568,18564,31824,43758,48620,43758,
31824,18564,8568,3060,816,153,18,1`). No 4-matching: weights
`w(0)=2`, `w(i)=1` else give every member weight `≥5` and total
ground weight `19 < 20`. The `H^k` candidates (`k=0..7`) have sizes
`257536, 257952, 258020, 258096, 258131, 258101, 258096, 258096`;
`P` beats the best (`H^4`) by 645. The two-special-point analogue
`{|E| + |E ∩ {0,1}| ≥ 5}` has 259352 members but ground weight 20
and contains the 4-matching `{0,2,3,4}, {1,5,6,7}, {8,9,10,11,12},
{13,14,15,16,17}` (falsifier control in `check_e18.py`) — exactly
one special point is forced.

**Upper bound (certificate).** Standard shifting: some extremal
family is shifted (compression, proved in Lean). Only masks of size
`≤5` are nontrivial: there are `12616` of them and `249528` masks of
size `≥6`, so it suffices to show at most `9248` small masks are
present (`9248 + 249528 = 258776`, and `P` attains `9248`).

Why size `≤5`, not `≤4`: the size-5 tradeoff layer is essential.
4-sets meeting `{0,1}` alone number 1240, against a popcount-`≤4`
target of 680 — extra 4-sets are only paid for by missing 5-sets,
which a `≤4` LP cannot see. Including the popcount-5 layer, the
shifted LP closes exactly at 9248 (computational discovery; proof
is the exact integer certificate):

| LP stage (discovery only) | optimum (small masks) | gap to 9248 |
|---|---:|---:|
| mono_shift + zero | 11533 | 2285 |
| + canonical pair + best-per-trigger pair22 | 9412 | 164 |
| + canonical triple | **9248** | **0** |

No quad rows are needed at `n=18` (contrast `n=17`, where 117 quad
rows appear in the certificate).

`cert.json` is an exact integer LP-dual certificate (`D = 1000`,
12174 rows) proving that bound from valid inequalities for shifted
families:

| row kind | count | inequality | why valid |
|---|---|---|---|
| `mono_shift` | 2527 | `x_m ≤ x_{m'}` | `m'` is a one-step shift-down of `m` |
| `pair` | 665 | `x_A + x_B ≤ 1` | 3 disjoint sets componentwise `≤ A` avoid `B`; with `B` they would be a 4-matching |
| `pair22` | 706 | `x_A + x_B ≤ 1` | 2 disjoint shadows of `A` and 2 of `B`, pairwise disjoint |
| `triple` | 880 | `x_A + x_B + x_C ≤ 2` | 2 disjoint sets componentwise `≤ A` avoid disjoint `B, C` |
| `zero` | 1083 | `x_A ≤ 0` | `a_j ≥ 4j+3` for all `j`: 4 disjoint shadows of `A` |
| `upper` | 6313 | `x_m ≤ 1` | trivial |

Weighted sum: every small mask gets coefficient `≥ D`, total RHS
`9248040 < 9249·D`, hence small count `≤ 9248`. The dual was found
by cutting-plane separation (canonical minimal triggers: for pair
rows `A` is componentwise-minimal given `B`; for triple rows `A` is
componentwise-minimal given `B ∪ C`), then rounded to the `D=1000`
grid with upper-row repair of coefficient deficits (total repair
34, RHS excess over `9248·D` only 40). The float LP is not part of
the proof.

**Verification.** `python3 check_e18.py` and `python3 -O check_e18.py`
re-derive every row's validity (witness construction included),
coefficients, RHS, construction size/weight, `H^k` neighbour sizes,
and reject mutated certificates (falsifiers). `pack_cert.py` (also
under `-O`) re-derives witness shift paths and checks the packed
Lean literals match `cert.json`. Exact integer arithmetic throughout.

**Lean.** Core only, split `E18Defs/E18Valid*/E18Coeff*/E18Count*/E18Rhs/E18Main.lean`,
kernel `decide` chunk checks each in its own process (single process
exhausts kernel-check memory). `E18.e18` is the unconditional exact
statement; `shifted_bound`, `P_no4`, `compression_exists` compose it.
Zero sorry/admit/native_decide/custom axioms; `#print axioms` standard
three only. See CI workflow `.github/workflows/e18-4-kleitman.yml`.

**General `m`.** See `GENERAL-M.md`: the same compression + shifted-LP
scheme is stated for all `m` at `s=4`, `c∈{1,2}`, with candidate
counts, the exact promotion test at `m=5` (`e(21,4)` / `e(22,4)`),
and the kill criteria. The clone inherits the plan, never the status:
`m=5` is not proved by anything here.
