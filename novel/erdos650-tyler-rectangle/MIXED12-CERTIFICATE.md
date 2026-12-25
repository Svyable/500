# Mixed12 next gate: sparse signed certificates

**Status:** certificate interface and exact worked example, not a closure of the maximal twelve-single profile. The preceding synthetic-extension result is kernel-certified on its own pin.

The general strict-elimination checker is sound, but the largest translate candidate pilot repeatedly evaluating all constraints failed to finish before runner shutdown. Do not rerun that expensive search. Emit compact integer witnesses once, then check only their stated linear identities in Lean.

## Inputs and stable indexing

Use the exact `Ledger` in `Mixed12Linear.lean`: `eqs` (each evaluates to zero), `pos` (each evaluates strictly positively), and `nz` (each evaluates nonzero). Coefficients are integer vectors of length eight, in the same coordinate order as `coords` in `Mixed12Norm.lean`: three left spacings, three right spacings, outer translate, optional extra doubled center.

For a `Pattern` in `Mixed12Catalog.lean`, all 672 candidate triples are `(cell,low,high)` with cell in 0…15, centers in 0…6, and low ≠ high. Use exact lists from `oneLedger`, `twoLedger`, `threeLedger`; indices are zero-based. `mixed12-hard-witness.json` records the 104 surviving individual candidates and 32 ordered pairs from the independent integer scan; it is not a trusted proof.

## Witness alternatives

1. **Forced NZ:** target index j in `nz`, a nonzero integer m, and sparse signed integer weights λ on `eqs`. Kernel verifies
   `Σ λ_i E_i = m N_j`.
   Under Sat, the left side evaluates to zero, while m ≠ 0 and the right target is nonzero. Contradiction.

2. **Strict Farkas:** sparse signed integer weights λ on `eqs`, and nonnegative integer weights μ on `pos`, with at least one μ positive. Kernel verifies
   `Σ λ_i E_i + Σ μ_i P_i = 0`.
   Under Sat the first sum is zero and the second strictly positive. Contradiction.

Reject out-of-range indices, zero NZ multiplier, negative positive-row weights, and empty/zero positive combinations. A certificate is checked by exact integer vector arithmetic, not by trusting its supplier or rerunning row reduction.

## Exact worked rejection

Pattern 35 (all four diagonal cells omitted), one candidate `(0,0,1)`. The five equations, in ledger order, are:

```
[-1,0,0,1,0,0,0,0]
[-1,-1,0,1,1,0,0,0]
[-1,-1,-1,1,1,1,0,0]
[0,0,0,3,0,0,1,0]
[0,0,0,3,3,0,-1,0]
```

NZ row 18 is `[1,1,0,1,0,0,0,0]`. Signed weights `[0,-3,0,1,1]` yield `[3,3,0,3,0,0,0,0]`, exactly 3 times NZ row 18. This single witnessed identity excludes the candidate. All numbers here were checked by exact integer arithmetic.

## Coverage obligations

- First independently certify the nominal-pattern generator's inclusion in the hard catalogue (largest two-hole slice is the bounded pilot; do not promote the externally computed table to an assumption).
- For each hard pattern, either give a witness against its basic ledger, or verify the center count (six with one extra, or seven), and give a witness for every omitted individual candidate.
- For ordered distinct-cell pairs of retained candidates, give a witness for each pair absent from the explicit compatible list. For each retained pair and any third retained distinct-cell candidate, give a witness for the three-ledger exclusion.
- Prove the two generic witness soundness lemmas once, then check only the finite vector identities with the kernel. Use the existing `no_three_double`/explicit-cover seam or the corresponding direct semantic composition. Discharge `ClosedTable` and independently replay the actual `nat_window_12_single_three_double_no_profile` consumer.
- Preserve prior exact pins; no main merge or total first-failure claim from a partial maximal-profile certificate.

## Last replay checkpoint

- Actual transport run [51747765269](https://github.com/Svyable/500/actions/runs/51747765269) stopped before evaluating any normalized/actual transport source, on a rank-cover lint at the older head. Do not treat `ClosedTable` consumer as certified.
- Rank generator replay subsequently succeeded. Latest real extraction run [51748387300](https://github.com/Svyable/500/actions/runs/51748387300), job 159975332551, failed at three localized elaboration sites: lines 65–66 need explicit `min'_le (Q i) (q j)` / `min'_le (Q j) (q i)` and typed membership arguments (inference chose ℝ); line 181 needs the equality orientation `he'.symm` after the `some` case, not substitution into the already-rewritten proof; line 103 has unused simp argument `he`. This is the next symbolic adapter repair; no further jobs launched from this checkpoint.
- Largest-two-hole catalogue-slice run [51748139584](https://github.com/Svyable/500/actions/runs/51748139584), job 159974545269, was still running when the lane stopped. Even a green single slice would not certify the other slices.
