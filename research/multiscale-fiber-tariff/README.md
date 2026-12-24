# Multi-scale collision tariff — donor synthesis

**Scope:** Mathlib-only finite proof, inspired by David Avezzano's independently
registered solution of the superlinear distinct-distance limit in Erdős #98 and
the eventual nonexistence consequence for #217. Neither original theorem is
claimed by Svyable; this package does not assert an asymptotic improvement of
#98, the exact crescent sizes, or a new result on #30/#460/#650/#241.

## Donor and verification

- External author: David Avezzano, [Hexagon 2612.05244v1](https://hexagonmath.org/2612.05244v1).
- [Repository, exact pin](https://github.com/DavidAvezzano/erdos-98-lean/tree/f407e59e5f60057d67b2a003d2c538127d8e75aa), Apache-2.0, original `NOTICE.txt` and `formalization.yaml` retained in the donor repository.
- [PALOMAR-2026-12-24-000240 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000240&version=1).
- [Full mechanical preflight](https://github.com/DavidAvezzano/erdos-98-lean/actions/runs/51504343251/job/159170360791) and [report artifact](https://github.com/DavidAvezzano/erdos-98-lean/actions/runs/51504343251/artifacts/17736666543) downloaded and inspected: pass/complete, zero errors/warnings, exact source SHA, 609 source headers, Comparator allowed only propext, Classical.choice, Quot.sound for both `Distances98.erdos_98` and `Distances98.erdos_217_finite`; Lean default kernel accepted, con-ron accepted 60,461 declarations in verified mode (exit 0), NanoDa accepted (exit 0). This verifies the official report, not a new local replay of all donor modules. The donor also credits ThVerg's separate approach and earlier work by Wang; priority is not asserted.

The synthesis uses conceptual mechanisms from `Astra98Verify.Scales`,
`Comparisons`, `Fourth`, `Saving`, and `Exclusion`. No donor Lean file is
copied or redistributed; the original proof is cited at its exact revision.

## New reusable finite interface

Let T be one finite global population, f a signature map, and S_i subsets of T
(not necessarily disjoint). For each positive threshold k_i and nonnegative integer
weight w_i define the exact demand
`D_i = max(0, |S_i| - (k_i-1)|f(S_i)|)`.
For any certified tariff budget B satisfying
`sum_{i : k_i <= d} w_i <= B*d` for all natural d,
the theorem `weighted_scale_surplus` proves

```
sum_i w_i D_i <= B sum_{t in T} |{s in T : f(s) = f(t)}|.
```

The right side is exactly the ordered collision-pair count
(`collision_energy_eq_pairs`). The point is to charge a global fiber only once
across overlapping scale families, while retaining the actual per-scale surplus.
No disjointification, independence, or uniform abundance assumption is needed.
Thresholds and tariffs can be selected adaptively provided the final cumulative
budget is proved. All positive integer thresholds with distinct labels and
weight 1 admit B=1 (`unit_tariff`, `all_threshold_surplus`). With a separately
certified cap C on every global fiber, replace the right side by B*C*|T|;
above k>C, positive demand is impossible. The singleton equality
`unit_tariff_sharp` and repeated-threshold `repeated_threshold_falsifier` show
that the constant and cumulative tariff premise are load-bearing.

Avezzano's dyadic `across_scales` uses abundance
m <= a*s_i*|S_i| and s_i^2*|f(S_i)| <= a*m for s_i=2^i, a>0.
Taking k_i=ceil(s_i/(2a^2)) gives
s_i*D_i >= m/(2a), and cumulative weight s_i on geometric thresholds has
budget 4a^2. This recovers his factor 8a^3; the general finite interface
retains exact density and admits other certified tariffs. This derivation is
written, not an import of the donor's large proof. Novelty of the underlying
inequality is not asserted.

## Three target connections, with exact gates

1. **Sidon / #30.** Use occurrence records as T and lag-triple signatures as f.
   [#103](https://github.com/Svyable/erdos-30/pull/103) gives the local multiplicity
   cap of four. Once exact positive/unspent lag vocabulary is matched, a scale
   subset with positive demand at threshold five is impossible. The generic cap
   implication is proved here; the cross-repository occurrence adapter is not
   yet supplied and this is not a new asymptotic Sidon bound.
2. **Erdős #241.** Use the multiplicity-certified unordered triple representation
   as T and its integer value as f. Upper collision energy can pay all simultaneous
   threshold-surplus claims, even if subsets overlap. Before plugging into
   Green/White, match the exact B3 bridge and compute the actual energy of the
   chosen records. No numerical improvement of White is claimed.
3. **Erdős #650 / #460.** A same-window or same-endpoint incidence ledger may use
   this if it provides one global record population, signature map, per-scale
   subsets and a single global energy cap. Existing #460 fixed-root congestion
   examples prohibit assuming such a cap uniformly from an independent prime
   price; #650 rank-specific overlaps prohibit dropping the common-window
   constraints. Thus these are typed prospective connections, not discharged
   applications or closures.

No copied donor proofs, no imported source licensing risk, no statement or status
changes to FC, no Palomar submission.
