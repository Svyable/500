# e(21,4) — exact integer dual certificate; Lean bridge pinned, not landed

Labels exact: **EXACT CERT** = integer certificate verified by an
independent exact checker (no floats, no solver); **COMPUTATIONAL**
= float LP used only to generate it; **CANDIDATE** = not yet a Lean
theorem in this repo. No novelty/priority claim — specialist audit
for the c=1 rungs e(13,4)/e(17,4)/e(21,4) is still owed.

## THEOREM (exact certificate, modulo the standard compression step)

`cert.json` is an integer LP-dual certificate at `D = 1000`:
81,141 weighted rows (mono_shift 70,484; pair 2,020; pair22 426;
triple 2,537; upper 420; zero 5,254), every row re-validated by
explicit shadow witnesses in `check_e21.py`, such that

- every mask `E ⊆ [21]` with `|E| ≤ 6` has total coefficient
  `≥ 1000` (minimum exactly 1000; mono rows contribute `+W` at the
  mask and `−W` at its one-step shift-down), and
- total RHS `= 63,156,031 = 63156·1000 + 31 < 63157·1000`.

Hence any **shifted** no-4-matching family on `[21]` contains at
most **63,156** masks of popcount `≤ 6`. With
`#{|E| ≥ 7} = 2,014,992` and `P = {E : |E| + |E ∩ {0,1}| ≥ 6}`,
`|P| = 2,078,148 = 2,014,992 + 63,156` (P-small `= 63,156`, ground
weight `23 < 24` so `P` has no 4-matching): the shifted-LP optimum
at `n = 21` is **exactly** `63,156`, upgrading PR #204's
COMPUTATIONAL float-IPM gap closure (`67,765 → 63,156.0`) to an
exact rational/integer dual. Quad rows are not needed. The
kill criterion (LP optimum `> 63,156`) is refuted exactly, not
just to float accuracy.

Generation (`gen_cert.py`, ~11 min, scipy 1.14.1 pin): rebuild the
`t5_triple.py` LP, extract the HiGHS IPM+crossover basic dual
(support 75,467 rows + 5,646 bound weights; mono weights up to
~8,212, degenerate flow-like cancellation), round at `D = 1000`,
repair the 28 masks landing at coefficient 999 by raising their
upper/zero weights. Excess over `63156·D` is 31 of the 1000
available — rounding is not tight. `check_e21.py` (stdlib only,
~14 s, passes under `python3` and `python3 -O`) is the verifier;
falsifiers (weight−1, rhs+1, mask flip, dropped row, D+1, invalid
triple) are all rejected; boundary control: 3 special points break
the weight bound (ground weight 24) and contain a 4-matching.

## FALSIFIER caught by the checker (correction, on the record)

The first rounded dual contained a pair22 row `x_2730 + x_∅ ≤ 1`
(weight 1000). That row is **not valid**: the two shadows of `∅`
coincide, so 2+2 shadows do not give 4 distinct disjoint members
(e.g. `{∅, {0}, {1}}` is shifted, no 4-matching, and violates
`x_{ {1} } + x_∅ ≤ 1`). `t5_primal.separate` generates 6 such
pair22-empty rows; they sat in the t5 LP pool, so PR #204's "only
valid rows" phrasing was wrong for those 6 rows (the other
596,761 rows are valid as argued). Dropping the 6 rows and
re-solving keeps the float optimum at exactly `63,156.0`, and the
certificate above uses only checker-validated rows, so the exact
bound stands. This PR also patches `t5_primal.separate` to skip
`B = 0` for pair22; re-verified locally: pair stage `67,765`,
rounds A/B/C `65,671 / 63,353.543474 / 63,156.0` unchanged,
596,761 rows.

## EXACT WALL — Lean bridge interface (pinned, clone of e17)

`e(21,4) = 2,078,148` remains **CANDIDATE** in-repo until the Lean
clone of `novel/e17-4-kleitman` lands. The interface it must
discharge, with e17 names:

1. `E21Defs.lean`: packed cert literals. Masks `< 2^21`, max
   weight `8,212,603 < 2^24`, so base-`2^24` packing (e17 used
   base-`2^17`); each row packs kind, masks, explicit shadow
   witnesses with one-step shift-down chains, and weight, as in
   `e17/pack_cert.py`. Scale: 81,141 rows vs e17's 9,608
   (~8.4×); chunk count must grow accordingly (e17: 16 packed
   groups, 4 coeff files, 4 validity files, 16 count files) —
   kernel `decide` throughput at this scale is the unknown.
2. `shifted_bound`: shifted `F` (list of masks `< 2^21`, nodup,
   `No4 F`) has `F.length ≤ 2078148`, via: small masks
   (popcount `≤ 6`) `≤ 63156` by the weighted-row argument
   (coeff `≥ 1000`, RHS `63,156,031`), large masks `≤ 2,014,992`
   by counting. Hypotheses exact: shiftedness is used only
   through mono rows and shadow membership (componentwise-`≤`
   shadows of a member lie in `F`); row validity is the witness
   data in (1), not the LP.
3. `compression_exists` / `CompressionHypothesis` at `n = 21`:
   some extremal family is shifted ((i,j)-compression + weight
   strong induction, as proved at `n = 17`). No new mathematics
   expected, but it is a proof obligation, not an import.
4. `P` construction: `P_length = 2078148`, `P_no4` by ground
   weight `23 < 24` (also `GeneralP.lean` at `m = 5`).
5. Composition `e21 : (∀ F, … → F.length ≤ 2078148) ∧ ∃ F, …`,
   zero sorry/admit/native_decide, `-DwarningAsError=true`,
   `#print axioms` standard three only, exact-head CI green.

Next flip: (1) packing + one coeff/validity chunk kernel-checked
to measure throughput, then scale chunks; in parallel the
specialist priority audit. Only after (1)–(5) is T5 a theorem and
`e(21,4)` solved in-repo; until then the exact label is
**EXACT DUAL CERT + CANDIDATE value**.
