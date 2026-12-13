# 482 — Zaremba bound 5 for powers of 11: auxiliary-seed attack

**Label: PURE Lean obstruction/mechanism core + computational checker.
Bound 5 for all `11^n` is NOT proved.** Prior lane (computational seeds +
written doubling): bound 5 for `11^n` whenever the odd part of `n` is ≤ 23.
This lane attacks the named flip — an auxiliary-factor / S2 seed with a
uniform two-step fold — and proves the natural uniformization is impossible,
with the exact first failing identity named. No Palomar / upstream action.

## Verdict

- **Extraction mechanism (Lean, `extraction_word`):** if a pure bound-5 word
  of denominator `T = 11^n` and an auxiliary bound-5 word of denominator
  `u·T` satisfy the link `r_aux + u·r_pure = σ·T` with `m·u + σ = 11`
  (`r` = prefix continuant, `m ≤ 5` the middle digit), then concatenation
  `pure ++ [m] ++ reverse(aux)` is a bound-5 word of denominator exactly
  `11·T² = 11^(2n+1)`. The link fires one-off: checker finds linked pairs
  for `(u,m,σ) ∈ {(2,5,1),(3,3,2),(7,1,4),(4,2,3)}`, `n ≤ 3`, each verified
  to concatenate to `11^(2n+1)`; e.g. `u=3, n=2`: `[3,1,3,1,1,3] ++ [3] ++
  reverse([5,5,2,1,1,2])` has denominator `11^5` (Lean `extraction_example`,
  by `decide`).
- **Pair obstruction (Lean, `pair_sign_obstruction`):** uniformizing via an
  auxiliary *pair* `(w, w')`, both denominator `u·11^n`, needs
  `a+a' = r+r' = σ·11^n` (so the pair concatenation lands on `u·11^(2n+1)`
  and the new prefix-continuant sum is again `σ·11^(2n+1)`; the recursion
  identity is `R+R' = 11^(n+1)(a+a') + (ε+ε')`, written below). That needs
  determinant signs `ε+ε' = 0`. But `a' ≡ −a`, `r' ≡ −r (mod 11)` and
  `−ra ≡ ε`, `−r'a' ≡ ε' (mod 11)` force `ε' ≡ ε (mod 11)`, hence
  `ε = ε'` for `ε,ε' ∈ {±1}`. **The opposite-sign pair does not exist, for
  any `u`, any `σ`, any `n ≥ 1`.** Exhaustive search `n ≤ 3` confirms zero opposite-sign
  pairs (same-sign sum-pairs do occur, e.g. u=3, n=3; computational).
- **Triple obstruction (Lean, `triple_obstruction`):** pair + extraction
  link together force `r' = u·r_pure`, so `u > 1` divides both `r'` and
  `q' = u·11^n`, contradicting the determinant `q's' − r'a' = ±1`
  (coprimality). So even a same-sign pair cannot carry the extraction link.
- **Classical fold wall (Lean, `fold_wall`):** middle digit `z−1`; odd step
  needs `z = 11`, digit `10 > 5`. Boundary `z = 6` is the largest fold
  preserving bound 5; `z = 7` already introduces digit 6 (checker controls).

## Why the pair recursion needs opposite signs (written)

For `W = w ++ [m] ++ reverse(w')`, `W' = w' ++ [m] ++ reverse(w)` with
`q = q' = u·11^n`, `r+r' = σ·11^n`, `m·u+σ = 11`: denominator
`Q = m·q² + q(r+r') = u·11^(2n+1)`. Prefix continuants:
`R = (mq+r)a' + qs'`, and `qs' = ε' + r'a'`, so
`R = 11^(n+1)·a' + ε'`; symmetrically `R' = 11^(n+1)·a + ε`. Hence
`R+R' = 11^(n+1)(a+a') + (ε+ε')`, and the invariant
`R+R' = σ·11^(2n+1)` with `a+a' = σ·11^n` holds iff `ε+ε' = 0` — exactly
what the mod-11 obstruction forbids. Splitting the last digit of one member
(`[...,d] = [...,d−1,1]`, flipping `ε`, sending `r ↦ q−r`) does not rescue
it: the pair sums are then no longer both `σ·11^n`, and the extraction link
for the split member forces `2a' = σ_link·11^n`, impossible by
parity/divisibility by 11 (written; checker verifies the arithmetic cases).

Concatenation of unequal exponents cannot land on a pure power either
(written): in `K(x,m,reverse y) = m·q·q' + r·q' + q·r'` with
`q = u·11^n`, `q' = u'·11^n'`, `u,u'` prime to 11, the three terms have
11-adic valuations `≥ n+n'`, `n'`, `n`; if `n ≠ n'` the minimum is attained
once, so the sum has exact valuation `min(n,n')` and is not a pure power
above that. Equal exponents and the link above are forced — and the link
cannot be carried by a uniform pair invariant.

## What transfers from powers of 7, and the first failing identity

The S1 invariant and `F_1` doubling transfer verbatim (digit bound and ends
are prime-independent). The odd step does not: classical fold middle digit
`p−1` is `6 > 5` already at `p = 7` and `10 > 5` at `p = 11`; the 7-work
escapes only via auxiliary/twisted structure, and this lane shows the
natural auxiliary-pair version of that structure is empty at any prime
`p ≥ 7` by the same mod-`p` sign forcing (`ε' ≡ ε (mod p)`, `p > 2`).
Reported bound-5 results for `7^n` (mathdiscoveries, unrefereed) are
seed-table + doubling, not a uniform odd-step invariant — consistent with
this obstruction. No unverified claim is copied as proved.

## Residual wall / next flip

Not ruled out: invariants where `a`-sum and `r`-sum are not both
`0 mod 11` (different `σ_a ≠ σ_r` with a compensating middle word of length
≥ 2, whose `r·r'` term must itself be invariant-controlled); cross-factor
states `u₁ ≠ u₂` with weights making the determinant-offset terms cancel
exactly; S2 1-end shapes with different link coefficients; or direct seed
search at odd `c = 25, 27, …` extending the settled odd-part frontier
without a uniform invariant. The decisive test for any proposed invariant:
write its `R+R'` identity and check the `ε`-offset term — if it is a nonzero
integer not divisible by `11^(n+1)`, the invariant cannot close.

## Files

- `ZarembaPrime11Aux.lean` — continuant matrix, determinant sign,
  concatenation formula, extraction identity, pair/triple obstructions,
  fold wall, finite seeds `c = 1,3,5,7,9` and extraction example by
  `decide` (no `native_decide`). Core-only Lean 4.36, zero sorry.
- `Axioms.lean` — `#print axioms` for headline theorems.
- `check_zaremba_aux.py` — independent exact checker: seed table re-verified,
  extraction links `n ≤ 3`, pair search (zero), mod-11 brute force,
  falsifiers (digit 10, broken link) and boundary controls (F6/F7).
  Explicit raises; survives `python3 -O`.
- `check.sh` — one-command certification. `lean-toolchain` pins v4.36.0.

## Certify

```sh
./check.sh
```
