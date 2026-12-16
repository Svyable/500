# General-`m` Kleitman bridge at `s = 4` — structural statement + exact promotion test

Status labels are exact throughout: **THEOREM** = proved (here or cited),
**CERTIFIED** = Lean kernel-checked in this repo, **COMPUTATIONAL** =
exact integer/float computation not part of any proof, **CANDIDATE** =
conjectured, **WALL** = named missing lemma. The clone inherits the
proof plan, never the proof status.

## 1. The family of problems

`e(n,s)` = max size of `F ⊆ 2^[n]` with no `s` pairwise disjoint
members. Fix `s = 4`, write `n = 4m + c`, `c ∈ {0,1,2,3}`,
`ℓ = 4 − c` (so `n = (m+1)s − ℓ`).

Known landscape (cited, not reproved here):

- `c = 0, 3` (`ℓ = 4, 1`): Kleitman 1968, all `m`. **THEOREM.**
- `c = 2` (`ℓ = 2`): Frankl–Kupavskii (arXiv:1701.04107), all `m`;
  extremal family `P = {E : |E| + |E ∩ {0}| ≥ m+1}`. **THEOREM**
  (classical); `m = 3, 4` additionally **CERTIFIED** in this repo
  (`e14`, `e18`).
- `c = 1` (`ℓ = 3`): open in general. `m = 3` (`e13`) and `m = 4`
  (`e17`) are **CERTIFIED** in this repo with extremal candidate
  `P = {E : |E| + |E ∩ {0,1}| ≥ m+1}`; `e17` is candidate-novel
  pending priority audit. For `m ≥ 5` the value is **CANDIDATE**.
  Note `ℓ = 3 > ⌈s/2⌉ = 2`, so this residue lies outside the
  Frankl–Kupavskii conjecture range `ℓ ≤ ⌈s/2⌉`; the `H^k` weighted
  families are genuine competitors here, not decorations.
- Large `s` (fixed `m`, `s ≫ 1`): Chi–Kupavskii–Sokolov–Wang
  (arXiv:2612.09792) determine `e(n,s)`; maximum attained by one of
  `m+2` two-valued-weight families (`H^k`, `k=0..m`, and `P`).
  **THEOREM** (cited). It does not cover `s = 4`, `m ≥ 5`.

## 2. Candidates, counted exactly (COMPUTATIONAL, closed-form sums)

`P_{m,c} = {E : |E| + |E ∩ [ℓ−1]| ≥ m+1}` (weights `2` on `ℓ−1`
special points, `1` else; ground weight `4m+c+ℓ−1 = 4m+3 < 4(m+1)`,
so no 4-matching — this part is a **THEOREM** for all `m, c`).

`H^k_{m,c} = {E : k|E| + |E ∩ A_k| ≥ m(k+1)}`, `|A_k| = 4m − kc − 1`,
`k = 0..m` (two-valued weights, ground weight `< 4` in threshold-1
normalisation; no 4-matching, **THEOREM** for all `m, c, k`).

Exact sizes by binomial sums (`P` beats every `H^k` in both open/
classical residues at every computed `m`; margin grows):

`c = 1` (`ℓ = 3`, `P` has 2 special points):

| m | n | \|P\| | max_k \|H^k\| | margin | LP vars (pc ≤ m+1) | P-small |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 9 | 481 | 480 | 1 | 130 | 99 |
| 3 | 13 | 7,936 | 7,924 | 12 | 1,093 | 837 |
| 4 | 17 | 128,888 | 128,768 | 120 | 9,402 | 7,218 |
| 5 | 21 | 2,078,148 | 2,077,008 | 1,140 | 82,160 | 63,156 |
| 6 | 25 | 33,386,850 | 33,376,224 | 10,626 | 726,206 | 558,624 |
| 7 | 29 | 535,378,816 | 535,280,536 | 98,280 | 6,474,541 | 4,982,445 |
| 8 | 33 | 8,576,551,888 | 8,575,645,696 | 906,192 | 58,115,146 | 44,732,442 |

`c = 2` (`ℓ = 2`, `P` has 1 special point; value classical):

| m | n | \|P\| | max_k \|H^k\| | margin | LP vars (pc ≤ m+1) | P-small |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 10 | 977 | 971 | 6 | 176 | 129 |
| 3 | 14 | 15,992 | 15,924 | 68 | 1,471 | 1,079 |
| 4 | 18 | 258,776 | 258,131 | 645 | 12,616 | 9,248 |
| 5 | 22 | 4,164,846 | 4,158,987 | 5,859 | 110,056 | 80,598 |
| 6 | 26 | 66,848,082 | 66,795,414 | 52,668 | 971,712 | 710,910 |

Falsifier controls (exact): one extra special point always breaks
the weight bound (ground weight `= 4(m+1)`) and an explicit
4-matching exists in the enlarged family at `m = 4` for both residues
(checked in `check_e17.py` / `check_e18.py`). Any general proof must
therefore use the exact special-point count `ℓ−1`, not `ℓ`.

## 3. The bridge (one mechanism, all `m`)

**Bridge lemma (THEOREM, proved in Lean at `m = 4`; standard
shifting in general).** Some extremal family is shifted
((i,j)-compression + weight strong induction). Hence it suffices to
bound shifted families.

**Reduction (THEOREM, all `m`).** Masks of popcount `≥ m+2` are
counted trivially (`4(m+2) > n` is false in general — the correct
statement: all sets of size `≥ m+1` may be taken, since
`4(m+1) > 4m + c`; the nontrivial layer is popcount `≤ m+1`, and
the size-`(m+1)` layer is the tradeoff layer that pays for extra
small sets). Precisely: with `L = #{E : |E| ≥ m+2}`,
`e(4m+c, 4) ≤ L + (max #popcount-≤(m+1) masks in a shifted
no-4-matching family)`, and `P` attains `L + P-small`.

**Shifted LP (definition, all `m`).** Variables `x_E ∈ [0,1]` for
`|E| ≤ m+1`; maximise `∑ x_E` subject to the valid shifted rows:
mono_shift, pair, pair22, triple, quad, zero, upper (definitions in
`README.md`; validity proofs are uniform in `m`: componentwise
shadows of a trigger lie in any shifted family containing it).

**Candidate bridge claim (CANDIDATE for `c = 1, m ≥ 5`; THEOREM at
the certified points).** The shifted LP optimum equals `P-small`
exactly, for every `m`, at `s = 4`, `c ∈ {1,2}`.

Certified instances: `(m,c) = (3,1) e13`, `(3,2) e14`, `(4,1) e17`,
`(4,2) e18`. In each case the LP optimum is attained at the `P`
indicator and an exact integer dual certificate (`D = 1000`) proves
it; complementary slackness holds row-by-row (every positive-weight
row is tight at `P`: mono rows join equal-status masks, pair rows
have exactly one mask in `P`, triple rows exactly two, upper rows
sit on `P` masks, zero rows off `P`).

What is *not* claimed: no uniform-in-`m` dual certificate is known
here. The dual weights at `m = 4` do not visibly follow a formula in
the mask type `(pc, |E ∩ [ℓ−1]|)` — coefficient of every small mask
is `≈ D` (exactly `D` up to rounding), but the row weights
themselves are irregular (max mono weight `68.7` at `n=18`,
`26.3` at `n=17`, in `D=1` units). A uniform proof needs either a
patterned dual (fractional covering of small masks by tight rows,
with weights given by a formula in `m` and the sorted mask) or a
different structural argument (induction on `m`, circle method,
stability). That is the **WALL**.

Negative results that constrain the search (COMPUTATIONAL, exact LP
optima):

- Layer-only LP (variables by popcount, matching constraints
  `∑ y_{k_i} ≤ 3`): gap at `n=18` is `10098 − 9248 = 850`; at
  `n=17`, `8001⅓ − 7218 = 783⅓`. Profile-by-special-points LP has
  the identical optimum (the extremal profile ignores the special
  points). **Averaging over permutations cannot close this problem;
  the shifted order is essential.** Any proposed uniform proof that
  only sees layer sizes is dead on arrival — this is a falsifier,
  not a heuristic.
- Popcount-`≤ m` LP (dropping the tradeoff layer): cannot close
  (at `n=18`, 1240 vs target 680; at `n=17`, optimum 1743 vs 1030).
- Pair+pair22 rows alone: `n=18` optimum 9412 (gap 164), closed
  only after triple rows. Row-kind necessity is `m`-dependent
  (`n=17` needed quad rows; `n=18` needed none).

## 4. Exact promotion test (next rung, falsifiable)

**Test T5.** Run the identical scheme at `m = 5`:

- `c = 1`: `n = 21`, candidate `e(21,4) = 2,078,148`
  (`P-small = 63,156`, LP vars 82,160). This would be a new exact
  value in the open residue (candidate-novel pending priority
  audit), *if* the LP closes and the certificate kernel-checks.
- `c = 2`: `n = 22`, candidate `e(22,4) = 4,164,846`
  (classical value; Lean certificate only).

Promotion criteria (all required; clone inherits plan, not status):

1. Cutting-plane separation with canonical minimal triggers
   (pair: `A` componentwise-minimal given `B`; triple: `A`
   componentwise-minimal given `B ∪ C`; pair22 best-per-trigger;
   quad separation if triple stalls) reaches LP optimum
   `= P-small` exactly (float optimum within `10⁻⁶`, then exact
   integer dual).
2. Integer dual certificate at some `D` with every small-mask
   coefficient `≥ D` and RHS `< (P-small + 1)·D`, verified by an
   exact checker with mutated-certificate falsifiers, under both
   `python3` and `python3 -O`.
3. Lean clone: compression + shifted bound + construction compose
   to the exact statement; every chunk file exit 0 with
   `-DwarningAsError=true`, zero sorry/admit/native_decide, axiom
   audit standard three only, exact-head CI green.

Kill criteria (any one kills the bridge claim as stated):

- LP optimum `> P-small` after exact separation of all row kinds
  (mono/pair/pair22/triple/quad/zero): the shifted-LP bridge is
  insufficient at that `m`; record the gap and the fractional
  extremal profile — do not add ad-hoc row kinds silently; a new
  row kind is a new bridge and must be named and proved valid.
- A weighted family (any weights, not only two-valued) or any
  explicit no-4-matching family larger than `P`: candidate value
  is false; `P` margin over `H^k` at `m=5, c=1` is only 1140, so
  this is a live possibility to check first by weight-space search.
- Dual rounding fails at every feasible `D` (RHS excess `≥ D`):
  certificate-format wall; report the best excess/`D` ratio.

Scaling note (COMPUTATIONAL): LP vars grow like `binom(4m, m)`;
`m = 6` already has 726k vars (`c=1`). Separation must stay
canonical-trigger based (never all-pairs over masks); triple
separation enumerates disjoint `(B,C)` pairs among positive-`x`
masks, which is the bottleneck to watch at `m = 5`.

## 5. What a uniform theorem would need (named obligations)

1. **Patterned dual or induction.** Either (a) explicit dual weights
   `w_m(row)` by mask type with coefficient identity
   `∑_{rows ∋ E} ±w = 1` for every small `E` and RHS `= P-small`,
   proved by binomial identities uniform in `m`; or (b) an
   induction removing 4 ground points that maps shifted extremal
   families at `m` to those at `m−1` with exact count recurrence
   matching `|P_m| − 16|P_{m−1}|` (compute this defect sequence
   first — if it has no closed form, (b) is unlikely); or
   (c) stability: near-extremal shifted families are close to `P`,
   plus a finite check — the layer-LP gap above shows stability
   must be in the shifted order, not in layer profile.
2. **Candidate optimality among weights.** Prove `P` beats every
   weighted family at `s=4, c=1`, all `m` (finite-dimensional
   optimisation over weight multisets; `H^k` are the two-valued
   local optima — margins in §2). This is necessary but not
   sufficient (Frankl–Kupavskii meta-conjecture is open here).
3. **Uniqueness/classification** is *not* required for the value;
   do not claim it from the certificate (dual degeneracy already
   at `m=4` blocks a naive complementary-slackness classification).

Until one of 1(a)–(c) lands, the honest label for general `m`,
`c = 1` is: **CANDIDATE value `|P_{m,1}|`, certified at `m = 3, 4`,
promotion test T5 stated exactly, WALL = uniform dual / induction.**
