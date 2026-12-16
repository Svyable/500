# Atlas 476 rank six, char 3: six-mark form `F`, shift invariance, four-operator reduction `H`

**Verdict: EXACT WALL (not solved), with the flip reduced to four
bases.** No proof and no falsifier for dimension six in characteristic
three, and nothing here touches arbitrary rank-six matroids. This lane
(i) writes the pinned char-3 six-mark value `E(a) = 2D(a) + C(a)`
(prior lanes `novel/476-char23-t10`, `novel/476-char23-divided`) as a
multilinear operator form `F` in the six marked projections;
(ii) proves `F` is invariant under scalar shifts in characteristic
three; and (iii) proves that trace-zero slots collapse `F` to a
four-operator form `H`, so the flip now has a sufficient four-basis
form: one trace-zero diagonal quadruple with `H != 0` forces a label
with `E(a) != 0`. No priority claim (Rota classical; formalization and
reduction only); no Palomar/upstream submission.

Prior state (unchanged): char-5 vector case certified (PR #21),
unrestricted vector case away from char 2,3, flag-adapted bases over
any field, char-3 flip "some label `E(a) != 0` for arbitrary char-3
bases, or bases with `E(a) = 0` for all `46656` labels", squared
placement sum `S(a)` as a second test, triple-repartition divided
count `G` as a third necessary condition.

## The forms `F` and `H`

For `6 x 6` matrices `A0, ..., A5` over a field `K`,

    H(B0,B1,B2,B3) = 2 * [tr(B0B1)tr(B2B3) + tr(B0B2)tr(B1B3)
                          + tr(B0B3)tr(B1B2)]
                     + sum over the 6 cyclic orderings of tr(B_i B_j B_k B_l),

    F(A0,...,A5)   = sum over the 15 choices of two single slots {i,j}
                     of tr(A_i) tr(A_j) H(remaining four slots).

**Identification (written; checker-verified).** For marked projections
`P_i = v_i phi_i` (`v_i` the marked vector of basis `i`, `phi_i` its
dual functional), `tr(P_i) = 1`, `tr(P_i P_j) = M_ij M_ji` and
`tr(P_i P_j P_k P_l) = M_ji M_kj M_lk M_il` in the transition entries
`M_ij = phi_j(v_i)`. Hence the pairing terms of `F(P_0,...,P_5)` are
exactly `2D(a)` (45 double transpositions) and the `4`-cycle terms
are exactly `C(a)` (90 four-cycles, both orientations), i.e.
`F(P_0,...,P_5) = E(a)`. The checker verifies this against the
permutation definition on identical and random `F_3` bases, including
the known controls: identical bases have exactly `16200` nonzero
labels and `E(0,0,1,1,2,3) = 2`.

## What is proved (Lean, `Char3H.lean`)

- **Multilinearity** of `H` and `F` in every slot
  (`H_add*`, `H_smul*`, `F_add*`, `F_smul*`, `F_zero*`, `F_sum*`).
- **Exact shift formula** `H_shift0`: shifting `B0` by `alpha * 1`
  changes `H` by `alpha * (2 * (three trace x pair-trace terms)
  + 3 * (the two triple-trace cyclic classes))`. In characteristic
  three with `B1, B2, B3` trace-zero the defect vanishes
  (`H_shift0_of_trace_zero`).
- **Shift invariance** `F_shift0`: in characteristic three,
  `F(A0 + alpha * 1, A1, ..., A5) = F(A0, ..., A5)`. Dimension six
  enters through `tr(1) = 6 = 0`; the remaining defect is `3 * alpha`
  times an explicit trace polynomial (the `linear_combination`
  cofactor in the proof: pair monomials `2 s_x s_y s_z p_lm` and
  triple monomials `s_i s_j (t_klm + t_kml)`), killed by
  characteristic three. The definition is symmetric in the slots, so
  the same holds in every slot (written; checker verifies all slots
  on random matrices). In particular `F` vanishes if any slot is a
  scalar matrix, and `F` descends to the quotients
  `D_i / K * 1` of the diagonal algebras — note trace-one projections
  never decompose as trace-zero plus scalar in characteristic three
  (`tr` is shift-invariant), which is why the reduction below is
  sufficient but not obviously necessary.
- **Reduction** `F_reduction`: if `tr A2 = tr A3 = tr A4 = tr A5 = 0`
  then `F(A0,...,A5) = tr(A0) tr(A1) H(A2,A3,A4,A5)` — only the
  singles pair `{0,1}` survives.
- **Sufficient test** `exists_F_ne_of_H_ne`: if `B2,...,B5` are
  trace-zero with `H(B2,B3,B4,B5) != 0`, `A0, A1` have trace one, and
  each `B_i` expands in a family `P_i` of matrices, then some indices
  give `F(A0,A1,P2 b2,P3 b3,P4 b4,P5 b5) != 0`. Applied with
  `A0, A1` marked projections and `B_i` diagonal in basis `i`
  (expanded in its marked projections), this is a label with
  `E(a) != 0`, finishing the char-3 vector case by the prior lane.
- **Controls**: `H = 2` on explicit diagonal trace-zero matrices over
  `ZMod 3` (eigenvalues `1,-1` on disjoint supports; the
  identical-bases witness, `H_example`); `H = 0` at zero
  (`H_zero`); shift invariance fails in characteristic five
  (`F(1, e0,e0,e0,e0,e1) = 2 != 0 = F(0, ...)` over `ZMod 5`,
  `F_shift_fails_char5`), so characteristic three and dimension six
  are both essential.

Lean: Mathlib pinned as in `novel/476-char23-t10`, Lean 4.36.0, exit
0, zero sorry/admit/native_decide, axioms subset of
`{propext, Classical.choice, Quot.sound}` for every printed theorem.

## Computational evidence (`check.py`, exact, both modes)

- `F(P(a)) = E(a)` on identical/random bases; identical count
  `16200`, `E(0,0,1,1,2,3) = 2` (positive controls).
- Reduction and shift invariance on random `F_3` matrices/bases, all
  slots; char-5 shift failure `2 vs 0` (boundary control).
- `H` witness `2`; `H(B,B,B,B) = 0` for the witness `B` (falsifier
  control: `H` vanishing on some trace-zero quadruples is compatible
  with `E` nonvanishing — the test is sufficient, not necessary, at
  the level of individual quadruples).
- `H != 0` search with `B_i = P_i(a) - P_i(b)` sampled: identical
  `134/200`, random `133/200`, flag-adapted `135/200`. No structured
  family suppresses `H`; this is evidence, not proof.

## Exact wall / next flip, ranked

1. **Four-basis flip (new sufficient form):** prove that for any four
   bases in dimension six over a characteristic-three field there are
   trace-zero diagonal `B_i` in each basis with `H(B2,B3,B4,B5) != 0`.
   Equivalently, no four bases kill `H` on all trace-zero diagonal
   quadruples. A falsifier — four bases with `H` identically zero on
   trace-zero diagonals — would kill this route only; it would not by
   itself give `E = 0` for all labels (shift invariance does not
   bridge trace-one projections to trace-zero slots), so the original
   flip, `S(a)`, and `G` would remain.
2. Original flip unchanged: some label `E(a) != 0` for arbitrary
   char-3 bases, or bases killing `E` (and now also `S`, `G`, and —
   for every choice of two distinguished bases — `H` on trace-zero
   diagonals of the other four).
3. Char 2 (`C5` realisation) and arbitrary rank-six matroids:
   unchanged, untouched here.

```bash
bash check.sh   # Lean build + axiom audit + python checker both modes
```
