# Atlas 339 · Erdős matching r=8, n=25, k=3 — first-five-coordinate patterns exactly tight

**Verdict: NOT SOLVED.** `f(25;8,3) ≤ 591261` for arbitrary families is
not proved here, and no fractional witness above `591261` is exhibited.
What is certified exactly: the pair-inequality relaxation restricted to
*first-five-coordinate patterns* has optimum exactly `591261`, attained
by the 2-star. So a beating fractional witness for the full relaxation,
if one exists, must depend on tail coordinates `e_5,e_6,e_7`
(0-indexed). This extends PR #15 (first-three coordinates, dual
denominator 2) and PR #26 (first-four, denominator 8; stacked, not on
main). Rank-7 novelty is out: Bence-Muk, arXiv:2612.17085 Remark 6.1
claims r=7 with certificates not formalized in Lean; r=8 at
`n=3r+1=25` is the next base case, and Question 6.2 there asks whether
the pair-inequality LP is exactly tight for every r.

## Exact statement

`f(n;r,3)` = largest family in `C([n],r)` with no three pairwise
disjoint members. At `(r,n)=(8,25)`:

```
clique:  C(23,8)            = 490314
2-star:  C(25,8) - C(23,8)  = 591261   (all 8-sets meeting a fixed 2-set)
```

Both have matching number ≤ 2, so `f(25;8,3) ≥ 591261`. The content is
the upper bound. By the link recursion in arXiv:2612.17085 (Lemma 3.1)
plus the r=7 base case, `f(25;8,3) ≤ 591261` would give the r=8, k=3
Erdős matching theorem for all `n ≥ 25`; that implication is
written/prior-art, not formalized here.

## Pattern relaxation (H=5)

Patterns `x_e = f(e_0,…,e_4)`, head counts `cnt(p) = C(24-p_4,3)`,
subject to

- (S) `f` nonincreasing in each head coordinate (shifted families),
- (P) canonical pair rows `f(head c) + f(head β(c)) ≤ 1`, β as in
  arXiv:2612.17085 Lemma 4.2 (β(c) = every second element of the
  complement of c), for non-threshold `c, β(c)`,
- (M) matching rows `f(head a)+f(head b)+f(head c) ≤ 2` for three
  pairwise disjoint 8-sets `a,b,c`,
- (T) `f(p)=0` if `p ≥ (2,5,8,11,14)` componentwise (threshold head),
- `0 ≤ f ≤ 1`.

Every full-LP feasible `x` depending only on the first five coordinates
induces such an `f` with the same objective `Σ_p cnt(p) f(p) = Σ_e x_e`
(S: choose extensions with ordered tails; T: a threshold head extends
to a threshold 8-set). Conversely such an `f` gives a full-LP feasible
pattern point. Hence optimum `= 591261` here means: no beating witness
is first-five-coordinate-measurable.

Generator reductions (not needed by the checker): threshold-head
variables eliminated (26,334 heads → 14,630 variables); canonical pair
rows pruned to componentwise-minimal ones (30,865 → 168; a dominated
pair row is implied by (S) plus the dominating row); matching rows
separated only over partitions of `[15]` into three 5-heads
(order-compression plus (S) implies the general row), with `0,1` in
different heads (tight at the 2-star). (S)+(P) alone has integral
optimum `624337 = 591261 + 33076`: matching rows are load-bearing.
Two lazy rounds of 5,000 partition cuts each (objectives 624337 →
592044 → 591261) reach the target.

## Exact certificate

`cert_H5.json.gz`: 11,942 dual rows (11,481 S / 157 P / 304 M) with
positive integer weights scaled by `D=32`. Every row carries its own
witness — (P) rows the set `c` (checker recomputes β(c) and the
heads), (M) rows three explicit pairwise disjoint 8-sets extending the
heads, (S) rows the domination — so `check.py` validates row validity
directly, with no solver and no enumeration of all rows, and verifies
in exact integers

```
R(w) + Σ_{p non-threshold} max(0, 32·cnt(p) − A_p(w)) = 32·591261 = 18920352.
```

Falsifiers rejected: target−1, negative/zero weight, reversed shift
row, overlapping matching edges, corrupted pair witness, dropped
heaviest row, inflated P/M weight. Boundary controls for the threshold
head and β pass. Run `bash check.sh` (`python3 -O check.py` and plain
`python3 check.py` both pass).

`Tail.lean` (core Lean v4.36.0, exit 0, `-DwarningAsError`, axioms ⊆
{propext, Classical.choice, Quot.sound}, zero sorry) proves the
milestone arithmetic, pattern counts, and the abstract scaled
dual-bound step. The numeric dual rows are checked computationally by
`check.py`, not by Lean; no such claim is made.

Generator: `generate.py` (HiGHS simplex via highspy, lazy partition
cuts from `sep_part.cpp`, minimal pairs from `pairs_min.cpp`) is
heuristic only; the checker is authoritative for the scoped LP. The
checker and generator are written for general H; only the H=5
certificate is included and certified here.

Label: **exact computational certificate for the H=5 pattern
relaxation** + written reduction. Not a proof of `f(25;8,3) ≤ 591261`,
not novel as a bound (star lower bound classical), no
Palomar/upstream/external action.

## Residual / exact wall

Missing implication, exactly one of:

1. **Close:** dual weights on (S)/(P)/(M) rows of the *full* (8,25) LP
   with `R(w) + Σ_{e non-threshold} max(0, D − A_e(w)) < D·591262` in
   exact integers (certificate lemma, arXiv:2612.17085 Lemma 4.3).
   Full size: 961,400 non-threshold variables, 5,191,560 shift cover
   rows, 841,098 canonical pair rows, matching rows over partitions
   of `[24]` (1,577,585,295 partitions). The H=5 pattern dual does
   not lift: extension rows with small tail coordinates are not valid
   pair/matching rows, which is exactly where tail dependence can
   enter.
2. **Beat:** a fractional feasible point of the full relaxation with
   value `> 591261`, which must depend on `e_5,e_6,e_7`. Next tests,
   with exact sizes: H=6 patterns (100,947 heads, 67,298
   non-threshold variables, 289,674 shift rows, 116,335 canonical
   pairs → 660 minimal; (S)+(P) optimum 630578, and with 5,000 lazy
   partition cuts the computational upper bound 609981.5 — not exact,
   not a witness); then H=7 (346,104 heads, 269,192 variables,
   1,312,311 shift rows, 370,885 canonical pairs → 2,574 minimal,
   partitions of `[21]` = 66,512,160). A beating H=6/H=7 pattern
   would be a full fractional witness; tightness would push any
   witness deeper into the tail. Solver scale on the shift-row
   network is the wall, not separation.
