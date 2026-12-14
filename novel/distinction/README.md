# Distinction, orientation and finite dynamics

**CLAIM under the repository certification convention.** Lean 4.36.0, Init only. Run `bash check.sh` in this directory with the pinned toolchain. The script compiles in a fresh directory, replays each module with leanchecker and checks the axiom dependencies of every public theorem. No Comparator submission or priority claim.

## Two exact tests

1. **Can the system consistently orient its poles?** For a connected family of allowed motions carrying a Boolean reversal flag, an orientation exists iff no closed motion at a basepoint reverses the poles (`orient_iff`). Construct the label by transporting from the basepoint. Two paths giving different labels would compose with an inverse into a reversing loop. Complementing all labels gives a second solution, so existence alone never chooses the sign on a nonempty system.
2. **Can every change advance a strict order?** For a deterministic map on a finite set, this holds iff there is a natural rank dropping by exactly one on every change (`finite_arrow_iff`), iff each orbit eventually reaches a fixed point (`rank_iff`). The rank constructed is the first hitting time of rest. Reverse its order to read it as progress. Injectivity then forces the identity map (`reversible_static`, applied to each orbit). Under merely nondecreasing integer observations the readings eventually stabilize, while states may continue cycling.

A symmetric start stays fixed under every symmetry commuting with the rule. An equivariant Boolean output cannot choose a pole there if that symmetry exchanges poles. The finite-state obstruction and the symmetry obstruction are independent. Adding a clock can avoid finite recurrence, yet leaves the symmetry obstruction intact if the clock is itself invariant.

## Ten paired tests

Numbers follow the original research questions. Lean declarations are in namespace Distinction.

| Question | Positive result | Obstruction or countermodel |
|---|---|---|
| 1. Distinction to asymmetry | Unequal scores give an equivariant comparison, `polar_choice` | Equality on two points permits exchange. `fixed_history` and `no_pole` rule out a deterministic equivariant selection at a symmetric start |
| 2. CISI | For positive parameters, equality with the vacuum fraction holds exactly when I H² = p, `index_iff` | Zero vacuum defeats the converse, `zero_vacuum` |
| 3. Time arrow | `finite_arrow_iff`, `rank_iff` | `no_strict` rules out perpetual strict growth for any observable into any strict transitive order on a finite-state stream |
| 4. Finite information | `repeats`, `locks`, `plateau` | `moving_plateau` toggles forever. The unbounded natural clock admits strictly increasing bounded readings n/(n+1) by `bounded_progress` in cross-multiplied form |
| 5. Axial selection | `orient_iff`, `axial_model` | `opposite_orientation` leaves a global sign choice |
| 6. Geometry from sources | Discrete flux is determined by a source and one boundary datum, `boundary_unique`. In a spherical lapse ansatz one reading fixes mass at known radius and vacuum parameter, `mass_identified` | `source_iff` requires zero net source on a periodic line. `gauge_freedom` leaves an additive flux constant. `vacuum_parameter` exhibits two distinct lapse values at zero vacuum parameter |
| 7. Cosmic trapping | `radial_test` classifies the signs of v+1 and v−1 | `compactness_ambiguous` gives opposite classifications at the same v². `marginal` treats equality |
| 8. Saturation dynamics | `growth_iff` determines the direction from the product at two times | `independent_trends` gives three outcomes for rising I when Λ varies. `histories` exhibits rescaling ambiguity over an entire record |
| 9. Recycling | `reset_realizable` constructs a signed ledger for any local path. `reset_cost` computes the exact external change | Positive production precludes simultaneous return of both readings. `reservoir_bound` bounds return time if each step produces at least one unit |
| 10. Geometry from observations | `triangle`, `dist_symm`, `metric_iff` show that Hamming distance is a metric exactly for separating tests | `same_separation_different_scale` shows that duplicating a test changes distances and a constant test collapses distinct states |

## What the models assume

Core and Geometry use arbitrary types. A finite cover is an explicit list, possibly with duplicates. The symmetry statement concerns deterministic commuting maps applied to a fixed initial state. It does not exclude asymmetric samples drawn from a symmetric distribution. The axial example uses a two-element azimuth action. The transport theorem assumes path composition, inverses and connectivity. The metric construction supplies neither dimension nor Lorentzian signature.

Horizons proves rational identities. Here p is a positive scale standing in for π, h models H², and v models HR in units c=1. The rational results do not instantiate irrational π. The sign convention assumes flat expanding or contracting radial factors v±1 up to positive normalization. It tests local trapping only. No event horizon, Einstein equation, entropy prescription or actual cosmic geometry is derived. When Λ is fixed and positive the product test simply tracks I. The time-dependent rescaling does not establish degeneracy once a factor is independently measured.

Balance uses signed integer accounts. Periodic flux means matching the two endpoint fluxes on a discrete segment. No premise equating information to a gravitational source has been supplied. The constructive ledger need not be nonnegative or bounded. The capacity bound uses a separate upper bound and minimum production assumption. Finite entropy alone is not a finite-state hypothesis.

## Joint memory threshold

[Joint.md](Joint.md) gives the exact hidden-state cost for arbitrary prescribed visible traces under either transport symmetry or synchronized stopping. It includes a sharp countermodel when both conditions are removed.

## Randomness, noisy decoding and coherent evolution

[Frontiers.md](Frontiers.md) ranks the new results and separates the score, terminal-label and joint visit-decoding assumptions.

## Exact unrestricted memory and reconstruction without poles

[Reconstruction.md](Reconstruction.md) gives the unrestricted suffix formula, the connected comparison criterion, an exact reservoir test, the symmetric rotation margin and the rational horizon inversions. It includes the finite checks and the scope of all ten questions. The original one-bit theorem appears in Difference.lean.

## Repeated updates and infinite records

[Repeated.md](Repeated.md) covers the sharp qubit optimization, tilted score, finite returns and seed costs. [InfiniteChannel.md](InfiniteChannel.md) develops the proposed perfect versus noisy channel threshold. Both notes delineate the Lean-checked statements and the remaining written bridges.

## Complete inverse for finite labelled metrics

[Inverse problem](Fibers.md) replaces the sufficient connectivity test by an exact finite decision procedure. It also gives an infinite connected family with no distance twins and two different orientations of the same table beyond reversal, plus one extra measurement that resolves every ambiguity. Use Search.lean for the proved algorithm and classify.py for an independent implementation with faster pruning.
