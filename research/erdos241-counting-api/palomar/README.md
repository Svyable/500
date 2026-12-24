# Erdős 241 — Green's upper bound (Palomar package)

**Label: classical formalization (Green 2001), self-assessed, no human
referee. Registry status: NOT submitted to Palomar — this package is
click-ready only; submission is Sven Hardy Benson's click.**

## What is proved

For `f(N)` the maximum size of a `B₃` subset of `{1, …, N}` (all
threefold sums distinct up to order), Green's bound

```
f(N) ≤ ((7/2)^{1/3} + o(1)) · N^{1/3}
```

exactly as Formal Conjectures states it:
`Erdos241.erdos_241.variants.upper_bound` over the FC definition
`Erdos241.f` (`FormalConjectures/ErdosProblems/241.lean`, FC main
retrieved 2026-12-23, Apache-2.0).

`Solution.lean` discharges the FC statement with
`Green241B3Interval.green_b3_counting_bound` from
`research/erdos241-counting-api` (Svyable/500 PRs #387, #398, #406,
#413), vendored into `proof/` (see below). The bridge is definitional:
`Erdos241Counting.f` unfolds through `Erdos241Counting.IsBr` to exactly
the FC filter predicate, so the two extremal functions are
definitionally equal.

## Vendoring

The 17 modules under `proof/` are byte-identical copies of
`research/erdos241-counting-api/*.lean` at Svyable/500 main
`68a90e3dd53020131ee6f9f17f2c5aae27958c7c`, so this package is fully
self-contained for registry submission (no path dependencies outside
the package). The development home of the proof remains the parent
project; this package is a frozen snapshot of it. The package CI
includes a drift check that fails if `proof/` and the parent project
ever diverge in-repo.

## Scope and residual

- **In scope:** Green's `(7/2)^{1/3}` upper bound only.
- **Residual (open):** White's improved constant
  `(2/0.574636066)^{1/3} ≈ 1.5155` (White 2024) — FC
  `erdos_241.variants.upper_bound_white` — is NOT in this package; in
  the parent project it is reduced exactly to a smoothing-certificate
  ledger at `γ ≥ 0.149272132`, and Green's own test function is proved
  capped below it (`γ(p) ≤ 0.1434`). The FC main question
  `f(N) ~ N^{1/3}` also remains open.
- **No novelty claim.** The mathematics is Green's (Acta Arith. 100
  (2001), Theorem 12 and §6); this package is a machine-checked
  formalization of it.

## Files

| File | Role |
|---|---|
| `Challenge.lean` | FC definition + statement verbatim, `sorry` placeholder by design |
| `Solution.lean` | Restates the FC definition and proves the statement via the parent project |
| `comparator.json` | Comparator config: modules, names, permitted axioms (standard three), nanoda enabled |
| `formalization.yaml` | Registry metadata (labels: self-assessed, no human referee) |
| `proof/*.lean` | The counting-api proof, vendored byte-identically (see Vendoring) |
| `verify.sh` | Full local verification (below) |
| `lakefile.toml` | Pins Lean/Mathlib v4.36.0; self-contained (Mathlib is the only dependency) |

## Verify

```sh
bash verify.sh
```

This checks: toolchain pin, no `sorry`/`admit`/`native_decide`/`axiom`
in `Solution.lean`, exactly one `sorry` in `Challenge.lean` (the
placeholder), proof-only build with `-DwarningAsError`, axiom audit of
`Erdos241.erdos_241.variants.upper_bound` (subset of
`propext, Classical.choice, Quot.sound`), `leanchecker` kernel replay,
and the Comparator run with nanoda + con-ron external kernels.

## License

Apache-2.0 for this package's code. The FC definition/statement in
`Challenge.lean` and `Solution.lean` are adapted from
google-deepmind/formal-conjectures (Apache-2.0, © The Formal
Conjectures Authors).
