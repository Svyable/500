# Kleitman general-m construction — count + no-4-matching (Lean)

Lane 1 of the above-Atlas bridge slate: uniform `e(4m+1,4)` mechanism.
This is the first certifiable core, **not** the upper bound.

**THEOREM (Lean, core only, standard axioms).** For every `m ≥ 1`,
the construction `P = {E ⊆ [4m+1] : |E| + |E ∩ {0,1}| ≥ m+1}`
(characteristic-vector representation, first two positions special)
satisfies:

- `Pvec_length`: `|P| = S(4m-1, m+1) + 2·S(4m-1, m-1) + S(4m-1, m-3)`,
  where `S a t = ∑_{k=t}^{a} binom a k` (Pascal `binom` defined in-file).
- `Pvec_no4`: no 4 pairwise disjoint members (weight argument,
  ground weight `4m+3 < 4(m+1)`; distinctness not needed).
- Controls: formula reproduces `|P| = 7936` at `m=3` (e13 rung),
  `128888` at `m=4` (e17 rung), and gives the `m=5` candidate
  count `2078148` at `n=21`.

**Candidate comparison at m=5 (exact binomial sums, computational).**
`H^k` sizes (`k=0..5`): `2077008, 2077008, 2075308, 2073608,
2072258, 2071258`. `P` beats the best `H^k` by **1140**, margin
growing in `m` (1, 12, 120, 1140, 10626 at `m=2..6`). The
construction is not the falsifier; the LP pattern is the test.

**Exact wall / kill criterion (armed).** Upper bound
`e(4m+1,4) = |P|` for general `m` is **CANDIDATE**, certified only
at `m=3,4` (e13/e17 LP-dual certificates). Promotion test T5:
shifted LP at `n=21` (popcount ≤ 6, 82160 vars, mono/pair/pair22/
triple/quad/zero rows) must close at `P-small = 63156`. If the LP
gap is not closable by the e17 row shapes scaled, uniformity as
stated dies and the lane demotes to per-rung cooking. See
`novel/e18-4-kleitman/GENERAL-M.md` (PR #183) for the full bridge
statement, layer-LP falsifier, and named obligations.

## Update (Dec 16): `H^k` competitors eliminated in Lean (`HCompetitors.lean`)

**THEOREM (Lean, core only, standard axioms).** The two-valued
competitors `H^k = {E : k|E| + |E ∩ A_k| ≥ m(k+1)}`, `|A_k| = 4m-k-1`
(GENERAL-M §2, previously computational/cited in this repo) are now
certified:

- `Wfam_no4_of_total_lt`: uniform mechanism — any weighted family
  `{v : wsum ws v ≥ t}` with `wtotal ws < 4t` has no 4 pairwise
  disjoint members. `P` and every `H^k` are instances.
- `Hfam_no4`: every `H^k` (`k+1 ≤ 4m`) has no 4 pairwise disjoint
  members, via exact ground weight `4m(k+1) - 1`
  (`Hweights_total`). The `-1` is load-bearing: at total `= 4t` a
  4-matching exists (falsifier in `check_h.py`).
- Exact counts via a proved DP bridge (`countGE_eq_filter_length`)
  + kernel `decide`: `P` beats **every** `H^k`, `k ≤ m`, by
  `12 / 120 / 1140 / 10626` at `m = 3 / 4 / 5 / 6`
  (`P_beats_H_m5`, `P_beats_H_m6`; margin sharp at `m=5`, `H^0`
  attains it). Independent audit `check_h.py` (binomial sums +
  brute force `m=1,2`, mutated-margin and boundary falsifiers)
  passes under `python3` and `python3 -O`.

**Exact wall (unchanged).** Competitor elimination is not the
upper bound: `e(21,4) = 2078148` remains **CANDIDATE**; the
shifted-LP gap at `m=5` / uniform dual (GENERAL-M §3–§5, test T5)
is still the wall. No claim against arbitrary weighted families;
no priority claim (`H^k` and margins classical/cited — the Lean
certification is what is new). Finite rungs `m ≤ 6` are not a
uniform margin theorem. Next flip: T5 LP separation with a named
new row kind, or a uniform-in-`m` margin proof `|P| > |H^k|`.

## Update (Dec 16): T5 primal reconstructed, pair stage exact (`t5_primal.py`)

**COMPUTATIONAL (float LP + exact separation oracles; not an upper
bound, no novelty claim).** The T5 primal artifact was absent in-repo;
`t5_primal.py` reconstructs it. Exact pair/pair22 separation via
componentwise-minimal triggers (mono makes `x` antitone, so the
minimal feasible trigger maximises `x_A` at fixed `B`, `|A|`):
stage-1 (mono+zero+upper) `76,906` -> pair+pair22 optimum `67,765`,
gap over `P-small = 63,156` shrinks `13,750 -> 4,609`. Controls:
`n=17` `8,691 -> 7,723`, `n=18` `11,533 -> 9,412` (the latter matches
GENERAL-M.md pair+pair22 value exactly); `P` indicator feasible for
all 247,987 generated rows; row validity re-derived independently;
mutated-objective and invalid-row falsifiers rejected; passes under
`python3` and `python3 -O`.

**FALSIFIER / boundary.** The five-trigger clique cut
(`T5FiveTriggerCut.lean`) has primal sum exactly `1` at the pair-stage
primal (integral vertex, 67,765 ones): tight, not violated — it
closes none of the remaining gap by itself. Seeded probe finds 5,149
distinct violated triple rows at that primal (validity checked), so
triple separation is the live next stage.

**EXACT WALL.** Triple-stage resolve: adding 2,500 sampled triple
rows to the 581k-row LP made HiGHS simplex exceed ~100 s/resolve
(observed); no triple-stage objective claimed. Kill criterion
unchanged: LP optimum `> 63,156` after exact separation of all row
kinds kills the bridge as stated; `e(21,4) = 2,078,148` remains
**CANDIDATE**. Next flip: faster triple separation/resolve (row
management, IPM, or variable elimination) or an exact integer dual
for the pair stage.

## Update (Dec 16): T5 triple stage — LP gap closed computationally (`t5_triple.py`)

**COMPUTATIONAL (float LP via HiGHS IPM + exact row-validity oracles;
not a Lean proof, not an exact rational dual, no novelty claim).**
The simplex wall was solver choice, not mathematics: `highs-ipm`
resolves where simplex exceeded ~100 s. Triple-stage trajectory
(exact pair/pair22 separation clean, worst = 1, at every primal):

- pair stage `67,765` (gap `4,609`) → +2,500 triple rows →
  `65,671` (integral, gap `2,515`)
- → +5,000 triple rows → `63,353.543474` (fractional, gap `197.54`)
- → +8,000 most-violated triple rows (x-weighted seeded probe;
  15,076 violated found, max row sum `2.5676`) → **`63,156.0`,
  gap 0**, primal integral and equal to the `P` indicator.

The round-C LP contains only valid rows (all 15,500 triple rows
re-derived by explicit shadow witnesses; `P` feasible for all
596,761 rows), so it relaxes the full shifted LP and its float
optimum equals the `P`-feasible value: the shifted-LP optimum at
`n=21` is `63,156 = P-small` up to float accuracy, quad rows not
needed, kill criterion not triggered. Controls: mutated-objective
and invalid-triple-row falsifiers rejected; objective below
`63,156` would contradict `P` feasibility.

**EXACT WALL (moved, not removed).** `e(21,4) = 2,078,148` remains
**CANDIDATE**: promotion now needs (i) an exact rational dual
certificate for this LP (extract IPM/simplex duals, round/verify
exactly), and (ii) the Lean bridge from the shifted-LP optimum to
`e(21,4) = |P|`. Next flip: dual extraction + exact verification,
then Lean closure; only then is T5 a theorem.

## Update (Dec 16): T5 exact integer dual certificate (`novel/e21-4-kleitman`)

**EXACT CERT (integer dual, independent stdlib checker; generation
COMPUTATIONAL; `e(21,4)` still CANDIDATE, no novelty claim).** The
round-C LP's crossover dual, rounded at `D = 1000` with a 28-unit
upper/zero repair, gives an exact certificate: 81,141 weighted rows,
every popcount-`≤ 6` mask coefficient `≥ 1000` (min exactly 1000),
total RHS `63,156,031 = 63156·1000 + 31 < 63157·1000`. So the
shifted-LP optimum at `n = 21` is exactly `63,156 = P-small`, not
merely float-closed; quad rows not needed, kill criterion refuted
exactly. Certificate, generator, checker (falsifiers rejected,
`python3` and `-O`), and the pinned Lean bridge interface:
`novel/e21-4-kleitman/README.md`.

**Correction.** The exact checker caught an invalid pair22 row
(`x_2730 + x_∅ ≤ 1`) in the first rounded dual: pair22 rows with
the empty mask are not valid (empty shadows coincide). The t5 LP
pool contained 6 such rows, so "only valid rows" above was wrong
for those 6. `t5_primal.separate` now skips `B = 0` for pair22;
trajectory re-verified unchanged (pair `67,765`, A `65,671`,
B `63,353.543474`, C `63,156.0`; 596,761 rows).

**EXACT WALL (moved again).** Lean clone of the e17 certificate
machinery at 8.4× row scale (base-`2^24` packing, compression at
`n = 21`, kernel throughput unknown) plus the specialist priority
audit. Until then: **EXACT DUAL CERT + CANDIDATE value**.
