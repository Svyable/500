# Atlas 476 char 2/3 + matroid priority · Atlas 399 box wall / T(10)

**Verdict: NOT SOLVED on either front. Exact residuals pinned below;
two new certified obstructions and one exact search certificate.**

## Rota rank six: where char 2/3 and matroids actually stand

Certified in this repo: six vector bases in characteristic five
(PR #21, merge `df25c00`, `ThreeMarks.rota_basis`, kernel `decide`
certificates, standard axioms), unrestricted vector case away from
char 2,3 (`away_basis`, Onn coefficient
`199065600 = 2^15·3^5·5^2`), and four flag-adapted bases over any field
including char 2,3 (`LastPair.adapted_basis`). A counterexample in
char 2/3 must make the last-pair test vanish for every row order and
every four-row layout (`LastPair.obstruction`).

**Priority audit (13 Dec 2026, unaudited beyond this scan).** Ercan,
arXiv:2612.11136 (7 Dec 2026), proves dimension `p` in characteristic
`p` — that is 5/5, not 6/5 — and regular matroids through rank 121 via
known Alon–Tarsi counts, which covers regular rank six but not
arbitrary rank-six matroids and not binary/ternary representable ones.
Ercan arXiv:2612.11180 gives regular ranks `m, m+1` from a nonzero
Alon–Tarsi count in order `m`. Rank-five matroid claims (Uyar, Zenodo,
12 Dec 2026; Hexagon two-sum/rank-five paper) are **CLAIM, not ours**,
unrefereed, no replay here. PR #31 in this repo (dimension `p+1`,
odd characteristic `p`) subsumes the char-5/dim-6 case as `p = 5`.
No source found proves or refutes dimension six in characteristic two
or three, or arbitrary rank-six matroids. **No priority claim.**

**Matroid reduction, exact.** Rank-six arbitrary matroid reduces to:
paving (proved all ranks, Geelen–Humphries; formalised in
`novel/476-paving`), regular (Ercan/Alon–Tarsi, external), direct sums
and two-sums of rank ≤ 4 pieces (repo direct-sum lane; Hexagon CLAIM
for two-sums), five bases adapted to a common flag with increments
≤ 2 (Ercan Thm 28, external), representable away from char 2,3,5
(Onn) and in char 5 (PR #21). The irreducible residual is therefore:
**3-connected, non-paving, non-regular rank-six matroids, in
particular binary (char 2) and ternary (char 3) representable ones.**
That is the same residual as the vector char-2/3 problem, one level up.

## The obstruction, certified

Diagonal marks cannot reach char 2 or 3. Coefficient representatives
by cycle type of the label permutation, computed by
`coeff_search.cpp` (positive controls: `m = 0` reproduces Onn's
`199065600`; `m = 3` reproduces the certified `829440 / 165888`):

| marks m | coefficients (cycle-type reps) | gcd | divided |
|---:|---|---:|---|
| 2 | 5308416, 1327104 | 1327104 | 4, 1 |
| 3 | 829440, 165888 | 165888 | 5, 1 |
| 4 | 125952, 24576, 10752, −3072, 33792 | 1536 | 82, 16, 7, −2, 22 |
| 5 | 16896, 6144, −1536, −4608, 4608, 6144, 1536 | 1536 | 11, 4, −1, −3, 3, 4, 1 |
| 6 | 1536, 1536, 0, −1024, 256, −1152, 576, 6144, 768, 5376, −384 | 64 | 24, 24, 0, −16, 4, −18, 9, 96, 12, 84, −6 |

Every gcd is divisible by 2, and every gcd with `m < 6` is divisible
by 3 (`Char23.diagonal_mark_gcds`, Lean `decide` on the arithmetic;
the lists are computational). The six-mark list is the exception in
characteristic three: coefficients mod 3 are
`[0,0,0,2,1,0,0,0,0,0,0]` (`Char23.six_mark_mod_three`; complete
eleven-type table — an earlier eight-representative sublist omitting
`5+1`, `4+2`, `3+2+1` gave the wrong gcd 128, corrected Dec 15 in
`novel/476-char23-divided`), so the six-mark
placed sum in char 3 is
`E(a) = 2·(double-transposition sum) + (4-cycle sum)` in transition
entries `M i j = (B i * W j) (a i) (a j)`. Random char-3 bases:
`E(a) ≠ 0` for 25431–30840 of 46656 label choices (20 trials,
computational). One label choice with `E(a) ≠ 0` finishes char 3;
proving one always exists is the exact flip.
Restriction families searched in `coeff_search.cpp` (sign patterns,
cycle-type restrictions, subgroup cosets, prescribed next-cell
patterns): sign/cycle/subgroup families keep all representative
coefficients even; prescribed-cell families produce odd coefficients
(e.g. `p_i(i+1) = i+2`, three marks: `19, 0, 0`) but those coefficients
do **not** collapse under the mark contraction — the odd entry is not
a placement sum. That distinction is the wall: Ercan's Thm C says the
same for incidence graphs (signed factorisation counts at rank six are
always divisible by 4 and by 3).

**What formal division would give.** Three marks:
`829440 + 165888·cubic = 2^11(405 + 81·cubic) = 3^4(10240 + 2048·cubic)`,
formally `1 + cubic (mod 2)`, `1 − cubic (mod 3)`. Four marks divided
by 1536: every coefficient `≡ 1 (mod 3)`, i.e. a permanent of
transition entries. Six marks divided by the true gcd 64: only the
`5+1` coefficient `576/64 = 9` is odd, i.e. the directed `5`-cycle
sum `C5(a) = Σ_{σ of type 5+1} ∏ M_{i,σ(i)}` mod 2 — not a hafnian
(the `2^3` coefficient divided by 64 is `96`, even) and not a
`6`-cycle sum (`−384/64 = −6`, even); see
`novel/476-char23-divided` for the correction, the symmetric-transition
vanishing of `C5`, and random-instance counts (17668–20160 of 46656
labels on random char-2 bases, computational).

**New Lean core** (`Char23.lean`, importing `Marks`):
`Triangle.marginal_general` — `∑ k, cubic i j k = (n+2)·pair + 2` in
any dimension/characteristic; `cubic_not_constant` — in char 3,
dim 6, the cubic is never constant (marginal forces pair `= −1`,
row sum forces `1`, six copies of `−1` sum to `0`); hence
`exists_cubic_ne_zero` and `exists_cubic_ne_one`. So in char 3 the
formally divided expression `1 − cubic` is **not** identically zero:
the missing step is realising the division by 81 as a placement sum,
not finding a nonvanishing cubic. In char 2 the marginal is
identically zero — the parity wall in cubic form — and no analogue is
proved here.

**Exact missing implication (Rota).** Char 3: prove some label choice
has six-mark `E(a) ≠ 0` above (equivalently a signed placement sum
realising `1 − cubic` or the four-mark permanent). Char 2: a signed
placement sum realising `1 + cubic` or the six-mark `C5` form up to a
unit — or a counterexample in either characteristic: six bases making
every last-pair test vanish. Either finishes the vector case; the
matroid case additionally needs the 3-connected non-regular residual
above.

## Trifference: box wall, 14% separation, T(10)

Merged PR #27 proves the binary-box wall: box incidence plus the
pair-overlap bound from minimum distance are simultaneously satisfied
at `M = (3/2)^n`, `r = 7n/50`, so pair counting cannot beat `3/2`.
The distance-reduction lane (`ef47383`, `beats_iff`) proves a uniform
exponential saving exists iff it exists for codes with pairwise
distances `> 7n/50` (14%). **No exponential saving is claimed here**;
the missing implication is exactly a uniform `|C| ≤ β^n`, `β < 3/2`,
for 14%-separated trifferent codes, which by the wall must use
integrality / higher-order structure (full Schrijver triple SDP or
third-order contact structure are the named next flips in PR #27).

`T(10) ∈ [31, 40]`: 31 certified in the moment lane, 40 conditional on
Kurz `T(9) ≤ 27`. New here (`T10.lean`, core-only Lean):
profile arithmetic at every size in `[32, 40]` (counts in
`[m−27, 27]` modulo Kurz; `m = 40` profiles `(13,13,14)`;
`m = 39` profiles within `(12..15)`), the moment-defect identity
(penalty sum `0` at the `m = 40` double counts, `78` at balanced
`m = 39` double counts — dispersion forced, not excluded), and an
exact search certificate: a 32-word set with **exactly seven** bad
triples (`code32near_badCount`, Lean `decide`; found by
`t10_search.cpp`, WalkSAT-style focused replacement). No 32-word
trifferent code is claimed; seven bad triples is the residual, and
random/annealing searches in this lane did not go below seven.

## Replay

```bash
bash check.sh        # Lean exit 0, -DwarningAsError, axiom audit, checker
python3 check.py && python3 -O check.py
```

Lean 4.36.0, Mathlib `fc4f59e` pinned via the three-marks lane.
Zero sorry/admit/native_decide/custom axioms; `#print axioms` ⊆
{propext, Classical.choice, Quot.sound} for every theorem above.
External enumerators/searchers are cross-checks, not proof premises.
