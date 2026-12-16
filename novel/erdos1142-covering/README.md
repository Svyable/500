# Erdős #1142 — covering obstruction

FC target: `Erdos1142.erdos_1142 : Infinite {n | Erdos1142Prop n}`
(google-deepmind/formal-conjectures@599cfdfc, category research open).
**Infinitude is open; nothing here claims it or its negation.**
Known examples: 4, 7, 15, 21, 45, 75, 105; Mientka–Weitzenkamp
(1969) excluded others ≤ 2^44.

## What is proved (THEOREM, classical mechanism formalized)

`Covering.lean`, core Lean only, no imports:

- `dvd_of_cover`: if `2^k (1 ≤ k ≤ t)` covers every nonzero residue
  mod a prime `q`, and `n` satisfies the #1142 property with
  `2^k + q < n` for `k ≤ t`, then `q ∣ n`.
- `dvd_2145_of_prop1142`: any #1142 number `n > 4109` is divisible
  by `3·5·11·13 = 2145` (2 is a primitive root mod each).
- Controls: `prop1142_105`, `not_prop1142_106`,
  `boundary_105_not_dvd_11` (size hypothesis load-bearing),
  `no_cover_7` (non-primitive-root primes give no cover — the
  adversarial constraint on naive primorial forcing).

`Prime` is a decidable no-proper-divisor check, equivalent to
Mathlib `Nat.Prime`; the FC-facing bridge (definitional unfolding +
that equivalence) is the named wall for a Palomar/FC package, not
formalized here.

## Verification

- `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Covering.lean`
  exit 0; `#print axioms` = `[propext, Quot.sound]` (standard subset).
- `check_covering.py` PASS under `python3` and `python3 -O`:
  independent residue/cover recomputation, q=7 falsifier, controls,
  boundary, finite search to 200000 empty (computational sanity only).

## Next flip

Adjoin further primitive-root primes (19, 29, 37, 53, …) as a
uniform family: `n > 2^(q-1) + q ⇒ q ∣ n` for each, i.e. candidate
density thinning by `∏ q` — the input every exclusion search past
2^44 needs, and the exact point where partial-residue primes
(7, 17, 23, …) must be handled by subgroup constraints instead.
