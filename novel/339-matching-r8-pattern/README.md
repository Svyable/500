# Atlas 339 · Erdős matching r=8, n=25, s=3 — pattern relaxation is tight

**Verdict: NOT SOLVED.** `f(25;8,3) ≤ 591261` for arbitrary families is
not proved here. What is certified exactly: the pair-inequality
relaxation restricted to *first-three-coordinate patterns* has optimum
exactly `591261`, attained by the 2-star. So no fractional pattern of
that form beats the star; a beating fractional witness for the full
relaxation, if one exists, must use tail coordinates (fourth coordinate
onward). Rank-7 novelty is out: Bence-Muk, arXiv:2612.17085 §6 /
Remark 6.1 already claims r=7 (see `novel/339-matching-clique` lane
notes); r=8 is the next base case (`n=3r+1`).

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
Erdős matching theorem for all `n ≥ 25`; that implication is written /
prior-art, not formalized here.

## What was tested

Full pair-inequality LP at (8,25) has 1,081,575 variables, 120,175
threshold-forbidden, 5,191,560 shift rows and 841,098 canonical pair
rows (counted exactly) before matching rows — beyond a direct
scipy/HiGHS solve in this lane. Instead, the fractional-pattern design
test: patterns `x_e = f(e_0,e_1,e_2)` (1,140 head patterns, counts
`C(24-e_2,5)`), subject to

- (S) `f` nonincreasing in each head coordinate (shifted families),
- (P) canonical pair rows aggregated by heads: `f(p)+f(q) ≤ 1` whenever
  some canonical pair `(β(c),c)` has heads `p,q` (1,417 aggregated rows
  from enumerating all `c`; β as in arXiv:2612.17085 Lemma 4.1),
- (M) matching rows aggregated by heads: `f(p)+f(q)+f(s) ≤ 2` whenever
  three disjoint head triples extend to three disjoint 8-sets
  (nested-Hall filler condition on third coordinates),
- `0 ≤ f ≤ 1`.

Results (HiGHS, then exact certification):

- (S)+(P) only: optimum `599829 = 591261 + 8568`, integral, star plus
  heads `(2,3,*)`, `(2,4,5)`, `(3,4,5)`. Pair inequalities alone do
  **not** close even the pattern relaxation; matching rows are
  load-bearing, and the excess is exactly those 18 head patterns.
- (S)+(P)+(M): one separation round adds 6,021 violated matching rows;
  optimum drops to exactly `591261`, and exact separation over the
  support finds no violated matching row. First-two-coordinate patterns
  are likewise exactly tight (optimum `591261`, star; computed, not
  separately certified).

## Exact certificate

`cert_pattern_r8.json`: 1,081 dual rows (491 S / 533 P / 57 M),
half-integer weights stored doubled (`D=2`). `check_pattern.py`
(`python3 -O`, explicit guards) re-derives canonical pair heads by
enumeration, validates every row directly (domination / canonical pair
/ disjoint heads + filler Hall), and verifies in exact integers
`A^T(2w) ≤ 2·cnt` componentwise with dual objective exactly
`2·591261`. Falsifiers rejected: dropped row, halved/inflated weight,
reversed shift row, target−1; boundary filler/overlap controls pass.
`Pattern.lean` (core Lean, exit 0, `-DwarningAsError`, axioms ⊆
{propext, Quot.sound}, zero sorry) proves the milestone arithmetic and
the abstract dual-bound step. Run `bash check.sh`.

Label: **exact computational certificate for the pattern relaxation** +
written reduction. Not a proof of `f(25;8,3) ≤ 591261`, not novel as a
bound (star lower bound is classical), no Palomar/upstream/external
action.

## Residual / exact flip

Missing implication, exactly one of:

1. **Close:** dual weights on (S)/(P)/(M) rows of the *full* (8,25) LP
   with `R(w) + Σ_e max(0, D − A_e(w)) < D·591262` in exact integers
   (certificate lemma, arXiv:2612.17085 Lemma 4.3), via warm-started
   HiGHS lazy-IPM at 1.08M variables — the pattern result says the
   dual optimum, if tight, is not head-only; or
2. **Beat:** a fractional feasible point of the full relaxation with
   value `> 591261`, which must depend on coordinates `e_3..e_7`
   (first-three patterns are certified tight). Next test in leverage
   order: first-four-coordinate patterns (4,845 heads; separation over
   support triples is the bottleneck — use branch-and-bound separation,
   not combinations), then tail-aware pattern classes
   `f(e_0,e_1,e_2, |e ∩ [12]|)`. A beating witness would design the
   next cut beyond pair inequalities; a tight first-four pattern would
   push any witness deeper into the tail.
