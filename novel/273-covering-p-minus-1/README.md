# Erdős #273 variant (p ≥ 3): explicit strict covering system

**Verdict:** complete, unconditional Lean formalization of the Formal
Conjectures variant `Erdos273.erdos_273.variants.three`. Classical result
(Selfridge-type example with moduli dividing 360), **not novel** and
**not** the main Erdős #273 question: with primes `p ≥ 5` the problem
remains open, and the modulus `2 = 3 - 1` is essential here (every class
has a private point mod 360; dropping any class breaks the cover).

## Statement (verbatim from Formal Conjectures)

```lean
theorem erdos_273_variants_three :
    ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
      c.moduli i = Ideal.span {↑(p - 1)}
```

`CoveringSystem` / `StrictCoveringSystem` replicate the Formal Conjectures
definitions (`FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean`,
Apache-2.0) so the statement matches exactly.

## The system

| residue | modulus | p = modulus + 1 |
|---|---|---|
| 0 | 2 | 3 |
| 1 | 4 | 5 |
| 1 | 6 | 7 |
| 3 | 10 | 11 |
| 3 | 12 | 13 |
| 5 | 18 | 19 |
| 29 | 30 | 31 |
| 11 | 36 | 37 |
| 35 | 40 | 41 |
| 11 | 60 | 61 |
| 71 | 72 | 73 |
| 107 | 180 | 181 |

Period 360 is a common multiple of all moduli; coverage is the finite
check on `n % 360` in `cover_mod`, discharged by a kernel `decide` check.

## Provenance / method

- Target selected Dec 13, 2026 after duplicate checks: no Palomar entry
  for Erdős 273 (registry API query, 0 entries); Formal Conjectures lists
  the variant as research solved with no formal proof linked. The
  neighbouring variant Erdős #1136 `multiples_of_three` was rejected
  because it is already Palomar-registered in a bundle, and Erdős #1122
  `variants.monotone` because a solved claim already exists elsewhere.
- Method shape (staged classes + residue invariant) follows the idea of
  [yuj1r0/dao42](https://github.com/yuj1r0/dao42) at Sven's request.
  That repository states no license, so it was used as reference/idea
  only; no code was copied. The covering system was found by independent
  search over moduli dividing 360 and minimized/verified by
  `check_covering.py` (positive, falsifier, and boundary controls;
  passes under `python3` and `python3 -O`).

## Verification

`bash check.sh`: grep for `sorry/admit/native_decide/axiom`, build with
`lake env lean -DwarningAsError=true`, audit `#print axioms` for
`cover_mod` and `erdos_273_variants_three` (standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`), run the checker.

## Residual / next flip

Main Erdős #273 (`p ≥ 5`) is untouched and open; known lower bounds force
any such covering to use a prime `> 56000`. Nothing here bears on it
beyond the parity observation that modulus 2 cannot be removed from
this system.
