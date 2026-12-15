# Atlas 482 · Zaremba bound 5 for 11^n: odd-exponent reduction

**Verdict: NOT SOLVED, bound 5 for all `11^n` not proved.**
Unconditional reduction: with the merged doubling fold and merged
seed table (odd `c ≤ 55`; aux lane had `≤ 23`), the residual is
**exactly odd `c ≥ 57`** — one finite seed search per odd `c`, no
even exponent ever needs a seed.

## Reduction

Lean `odd_reduction` (schema over any exponent property `P`):
doubling closure `P c → P (2c)` plus `P` at every odd exponent gives
`P` at every positive exponent, by strong induction.
`frontier_tower`: a seed at `c` settles the whole tower `c·2^j`.
Instantiated in writing by `P c` = bound-5 stable-endpoint word of
denominator `11^c`, using the merged doubling fold
`w ↦ w[:-1] ++ [w[-1]+1, w[-1]−1] ++ reverse(w[:-1])` (denominator
squares, digits/endpoints preserved; checker re-verifies seeds
`c = 1,3,5,7,9` and one fold each).

Seed-offset necessity (Lean `seed_offset_exact`): an extraction
concatenation `11^n·(m·u·11^n + (u·r + r'))` landing exactly on
`11^(2n+1)` forces offset `u·r + r' = 11^n·(11 − m·u)` — divisible
by `11^n`, quotient exactly `11 − m·u`. `seed_offset_overshoot`:
`m·u ≥ 11` with positive offset overshoots, no landing. Any proposed
uniform invariant whose offset is not so divisible cannot close —
the decisive test for new invariants, before any search.

Fold wall (Lean `fold_wall`): classical fold middle digit `z−1 ≤ 5`
iff `z ≤ 6`; at `z = 11` the digit is **10 > 5**. Boundary `z=6`
passes, `z=7` already fails.

## Verification

| Check | Result |
|---|---|
| Lean 4.36.0 core, `-DwarningAsError=true` | exit 0 |
| `sorry/admit/native_decide/axiom` | none |
| Axioms (5 theorems) | ⊆ {propext, Classical.choice, Quot.sound} |
| Independent checker `../cook3-check_all.py` (+`-O`) | seeds `c=1,3,5,7,9` continuants `=11^c`, gcd 1, fold `→11^(2c)`; odd-part decomposition `n<500`; offset identity/divisibility; overshoot + digit-10 falsifiers |

## Residual / next attack

Residual: odd `c ≥ 57`, each a finite seed search (prefix +
progression scan; random numerators are hopeless at length ~150).
Next attack in leverage order: (1) seed search at `c = 57, 59, …`
extending the frontier — each seed closes its whole tower by
`frontier_tower`; (2) a uniform odd-step invariant passing the
offset-divisibility test above (auxiliary-pair form already
obstructed: determinant signs forced equal mod 11). No finite menu
of symmetric centres can work (merged `center_capacity`).
