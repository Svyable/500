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


## Actual Sidon client (follow-up)

This project now directly composes the generalized tariff with the exact local
positive-lag vocabulary of [Svyable/erdos-30 #103](https://github.com/Svyable/erdos-30/pull/103),
revision `77d6d20523c38dead9fc68c2f4779188ca44952a`. Its public source
`research/sidon-lag-rigidity/SignedLagRigidity.lean` is fetched only into the
build directory, verbatim, under SHA-256
`2adb02f5fb61c251ef0104ccd4da10d51e4013df8f278c400627962560bf6a16`;
the original repo and source attribution remain intact. No changes are
made to that draft or Muse's separate packet. Run `bash fetch-sidon.sh`
before the local Lake build.

For a finite population O of pairs (integer location, positive lag triple)
that genuinely realize a finite integer Sidon set, the new Lean client proves:

- Every signature fiber has at most four records,
  using `SidonLagSplit.finset_rigidity` itself.
- Every repeated signature is a quartet triple, so two distinct repeated
  signatures cannot contain the same lag pair by `SidonLagSplit.hpair`.
- If V is any finite pool containing every recorded lag, each repeated
  signature contributes three distinct pairs; therefore
  3 * (# repeated signatures) <= choose(|V|,2).
- Only repeated records have collision cost above one. Their number is
  at most four times the repeated-signature count. Consequently ordered
  collision energy <= |O| + 4 * choose(|V|,2), as well as <= 4|O|.
- The final multiscale tariff pays
  B * min(4|O|, |O| + 4*choose(|V|,2)).
  This is an actual "choose your tariff" composition, not an assumed
  multiplicity or a missing geometry premise.

Eight named new client declarations, including the pair budget and both
tariffs, passed the exact combined source typed Lean test. The separate
source-module replay at the final branch head is the release gate. The
statement is finite positive-lag vocabulary, not the private globally
unspent ledger of Muse and not a new asymptotic result for Erdős #30.
