# Atlas 339 · Erdős matching r=8 — Lean verifier soundness

**Verdict: EXACT WALL (not solved in Lean end-to-end).** The full dual
certificate in `novel/339-matching-r8-tail/` (PR #47, 1,915,570 rows,
`D = 2048`, `B = 1210903022 < 2048·591262`) remains computational +
written. What lands here is the largest certifiable Lean core downstream
of shiftedness: every row kind's validity, exact-integer dual
aggregation, and checker soundness composed to `∑_{e∈V} x_e ≤ 591261`,
core Lean v4.36.0, exit 0, `-DwarningAsError`, zero sorry, no
`native_decide`, axioms ⊆ {propext, choice, Quot.sound} (choice =
Classical.choice, from the indicator/delta definitions).

## Proved in `Verifier.lean` (641 lines)

Edges are increasing vectors `Fin 8 → Nat`, 0-based, `τ = (2,5,…,23)`.

- **Threshold rows** (`threshold_forbidden`, general `r`, `3r ≤ n`):
  shifted + no-3-matching + `e ≥ τ` is impossible — the three residue
  sets `(3k)`, `(3k+1)`, `(3k+2)` lie below `e`, hence in `F`, pairwise
  disjoint. Boundary control: `residue 1` is not `≥ τ`.
- **Shift rows** (`shift_row`): `u ≤ v` componentwise, `u` valid ⇒
  `x_v − x_u ≤ 0`.
- **Matching rows** (`matching_row`): pairwise disjoint `a,b,c` ⇒
  `x_a + x_b + x_c ≤ 2`.
- **Pair inequality, witness-carrying** (`pair_row`,
  `pair_row_of_dominates`, `dominatesPair_mono`): if `e` dominates two
  valid disjoint sets `a, b` both disjoint from `c`, then
  `x_e + x_c ≤ 1`. No `β(c)` characterisation is assumed: a certificate
  row must carry witnesses `a, b`. Monotonicity in `e` is why canonical
  rows suffice given shift rows — *if* `β(c)` itself dominates such a
  pair, which is exactly the unformalised Lemma 4.2 content.
- **Dual aggregation** (`aggregate`): nonnegative weights on valid rows
  give `∑_e A_e x_e ≤ R`, by list finite-sum interchange
  (`sumI_interchange`), exact integers, no Mathlib.
- **Checker soundness** (`checker_sound`, `bound_of_checker`):
  `D·∑_e x_e ≤ B := R + ∑_{e∈V, non-threshold} max(0, D − A_e)` for
  `0 ≤ x ≤ 1` vanishing on threshold variables; `B < D·591262`, `D > 0`
  forces `∑_e x_e ≤ 591261`. Strictness is load-bearing
  (`boundary_strictness`); the stored `B` does not certify `≤ 591260`
  (`numeric_margin`, margin exactly 1554 scaled units).
- **Witness-carrying certificate interface** (`CertRow`,
  `CertRow.row_valid`, `verifier_sound`, `verifier_sound_card`): shift /
  pair / matching rows bundle weights, geometric witnesses, and
  membership in the variable list `V`; over any nodup `V`, a sound
  threshold labelling, and the numeric hypothesis
  `boundB D (cert.map toRow) V thr < D·591262`, the conclusion
  `∑_{e∈V} x_e ≤ 591261` follows in Lean. Delta-sum evaluation
  (`sumI_delta`) is where nodup + endpoint membership are consumed.

`check_verifier.py` mirrors the checker arithmetic in exact integers
with positive / boundary (`B = D·target − 1` accepts, `B = D·target`
rejects) / falsifier controls (dropped row, inflated weight, reversed
shift, pair witness meeting `c`, threshold mislabel, negative weight,
endpoint outside `V`, target−1), all under `python3 -O` with explicit
guards. Run `bash check.sh`.

## Exact remaining gap (quantified)

`f(25;8,3) ≤ 591261` in Lean still needs exactly four inputs, none
hidden inside the theorems above:

1. **Shifting/compression existence.** Some shifted `F'` with
   `|F'| = |F|` and no 3-matching. Everything here is downstream of
   shiftedness. This is the classical (i,j)-compression termination +
   cardinality + matching-preservation package; no part of it is in
   core Lean here.
2. **Variable enumeration.** A nodup `V` of the 961,400 non-threshold
   edges (120,175 threshold edges excluded from 1,081,575) with
   `∑_{e∈V} x_e = |F|`. Packed at 5 bytes/edge (40 bits) that list is
   ≈4.8 MB as data; as a Lean term it needs an index-based
   representation (below).
3. **Row translation + pair witnesses.** The stored certificate's
   670,303 pair rows store only `c` and rely on `β(c)`; witness-carrying
   form needs two extra edges per pair row: +6,703,030 bytes packed
   (5 B/edge) or +4,021,818 bytes as 3-byte variable indices.
   Equivalently, formalise `β(c)` and prove it dominates two disjoint
   sets avoiding `c` (Lemma 4.2), discharging witnesses by computation
   per row instead of storage.
4. **Kernel evaluation of `B`.** `boundB` as defined is the abstract
   specification: `acoef` per variable over all rows is the naive
   `961,400 × 1,915,570 = 1,841,628,998,000` coefficient operations
   (`cert_scale`). A sparse aggregation touches only the
   `2·(1,197,723+670,303) + 3·47,544 = 3,878,684` stored coefficient
   terms plus 961,400 slack terms — but its soundness against
   `boundB` (array-fold invariant) is not proved here, and
   `native_decide` is banned (it would add `Lean.ofReduceBool`).
   `CertRow` terms are a soundness interface, not a storage format:
   endpoint membership proofs in a 961,400-element list cost
   O(position) constructors each, ≈3.88M memberships at average
   position ≈480,700, i.e. ≈1.9×10¹² proof constructors if stored
   naively. The executable format must be index-based (rows over
   `Nat` indices into an `Array` of packed edges) with a proved
   sparse-fold bridge to `boundB`.

Next flip, in leverage order: (a) index-based sparse checker +
fold-soundness bridge to `boundB`, evaluated by compiled `#eval`
replay against the int64 checker's `B = 1210903022` (still not a
kernel proof, but pins the format); (b) `β(c)` witness extraction in
the generator + witness-carrying re-encode, so pair rows validate
without Lemma 4.2; (c) compression existence — the only genuinely
mathematical (non-engineering) gap; (d) kernel `decide` feasibility
test at 1/100 scale before claiming (4) is closable by brute force.

Label: **Lean-certified verifier soundness downstream of shiftedness**
+ exact wall. Not a proof of `f(25;8,3) ≤ 591261`, not Palomar-ready,
no upstream/external action. Prior art: Bence-Muk arXiv:2612.17085
(r ≤ 6 Lean, r = 7 certificates author-checked); this lane is the
r = 8 base case only, and r = 7 replay + link recursion for `n > 25`
remain separate residuals.
