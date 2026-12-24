# Erdős 241 — Green's upper bound (Palomar package)

**Label: classical formalization (Green 2001), self-assessed, no human
referee. Registry status: NOT submitted to Palomar — this package is
a submission candidate awaiting official mechanical preflight; submission is Sven Hardy Benson's click.**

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

This root-only snapshot packages the Green endpoint’s eight-module proof closure from Svyable/500 commit `7233e521eca9ead490c7251b083c28adc401c0cd` (the previous vendored package). The mathematical proof is unchanged, with module-system headers, public visibility and an explicit type annotation at the final `Tendsto.max` step supplied for current Palomar acceptance; White modules are omitted. The development home remains `research/erdos241-counting-api`. This is a submission-only branch, never to be merged into main.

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
| `comparator-erdos241-green.json` | Comparator config: modules, names, permitted axioms (standard three), nanoda enabled |
| `formalization.yaml` | Registry metadata (labels: self-assessed, no human referee) |
| `proof/*.lean` | The counting-api proof, module-system port of the vendored Green closure (see Vendoring) |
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

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.
