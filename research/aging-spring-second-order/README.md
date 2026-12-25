# Aging spring: certified second-order physical last-zero expansion

**Held research draft, no registry submission, no upstream merge.**

Read [the short research note](RESEARCH_NOTE.md) for the exact theorem,
the proof mechanism, and the priority/statement boundaries.

## Certified complete mathematical source

Immutable pin [e5504d9a234f5e11b3f080d59d01feadffc44c77](https://github.com/Svyable/500/tree/e5504d9a234f5e11b3f080d59d01feadffc44c77/research/aging-spring-second-order).
[Full exact-head CI](https://github.com/Svyable/500/actions/runs/51833786156):
143 named standard-only axiom audits, independent Lean kernel replay of
all 18 modules, warning-fatal source build, no admissions, 392,648 exact
rational controls under both normal and optimized Python.
The independently isolated small-ε physical core also passed on this head.

- `RootExpansion.lean`: `physical_last_zero_expansion`: actual normalized terminal
  last zero, explicit r1 and r2, uniform cubic displacement error.
- `PhysicalTime.lean`: `physical_time_last_zero_expansion`: original physical
  differential equation and terminal data; error in physical units O(ℓh³),
  with the exact freeze and small-h conditions.
- `FreezeInverse.lean`: `physical_epsilon_last_zero_expansion`: for every fixed p>0
  and every sufficiently small ε>0, supplies a large-z freeze and the
  physical theorem; no unproved small-h hypothesis.
- `Dimensionless.lean`: `dimensionless_root_integrals`: actual p-independent
  response factors, both Wronskian integral identities, and separately
  retained quartic, iterated first-response and cross-curvature terms.
- `Dimensionless.lean`: `actual_p_one_root_coefficients`: the two corrections
  vanish at p=1; the entire normalized exponential profile is exact.

## Reproduce

Lean 4.36.0, Mathlib fixed at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
From this directory:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true FreezeInverse.lean
lake env lean -DwarningAsError=true Dimensionless.lean
lake env leanchecker --verbose FreezeInverse
lake env leanchecker --verbose Dimensionless
python3 check.py
python3 -O check.py
```

The CI workflow also performs the corresponding direct source and
independent kernel checks for every dependency module.

The terminal model is mathematically complete for the stated
second-order threshold and explicit integral coefficients.
No numerical enclosure of constants, historical priority, all-orders claim,
or arbitrary-trajectory terminal-velocity/zero-count theorem is asserted.
Krisner–Troy, Long and Leander are substantive prior work; see the note.
