# Polygon fuel: exact saturation and certificate scissors

Inspired by Steinhaus's *Mathematical Snapshots* and Moser's polygon extension. Level 0 is the base operator; level k+1 applies the level k operator to its own input n exactly n times. With base n^n, triangle(2)=4, square(2)=256, and circle(2) is already enormous.

**New interface, not a priority claim:** evaluate the clipped value using finite natural-number arithmetic and stop as soon as the cap is reached. For a base map f and a capped implementation g agreeing on inputs <= c, with g(c)=c, exactness at every nesting depth holds **if and only if** f never sends a value >= c below c. Global monotonicity or extensivity is not needed. This is the precise hidden premise, proved both ways; a nonextensive crossing supplies the negative control.

## Why this is useful
- `moserCapped_eq_cap_iff`: exact numerical threshold comparisons without allocating massive integers. Clipped multiplication avoids materializing n^n.
- `moserCapped_fuel`: an arbitrary endofunction whose state has stabilized by a certified finite horizon c has the exact same outcome under gigantic polygon fuel and the smaller clipped fuel. Not a claim that all transitions stabilize, or that a larger fuel budget proves a conjecture.
- A five-stage finite process has the same final state under circle fuel as under five certified steps. This is suitable for finite closure/adoption, exact certificate search with a known finite termination horizon, and fixed-point client interfaces (e.g. MathEconLib's fair iteration work).
- Independent finite map checks test the necessary-and-sufficient cap barrier even for nonmonotone maps, as well as triangle, square, circle threshold and one-at-any-depth controls.

## Sharp rank-budget certificates

A state space need not be finite. If an integer rank increases strictly whenever the transition changes the state, and the rank on the actual orbit is bounded by B, the orbit is fixed after B minus its initial rank steps (`rank_budget_stabilizes`). The capped chain attains the bound; a Boolean two-cycle shows that a bounded rank without progress is insufficient.

For an inflationary operator on finite fact sets, the exact guaranteed budget is the carrier cardinality minus the number of facts already present (`finset_budget_stabilizes`). `finset_polygon_fuel` substitutes the corresponding clipped polygon fuel in the actual iteration. This counts missing facts rather than the number of possible subsets and does not require order monotonicity of the transition. A least closure claim would additionally require monotonicity or an appropriate soundness/fairness contract; this package only asserts stabilization.

## Verification
Standalone Lean 4.36.0, pinned Mathlib. `PolygonFuel.lean` has 32 named audit targets and no admissions. Source pin `cedfa2154bdc090b2f3d4b2a2db768159b9c0282` passed [dedicated CI](https://github.com/Svyable/500/actions/runs/51710907330/job/159854594076): 18,252 build jobs, warning-fatal direct elaboration, leanchecker, and all 32 standard-only axiom audits. Both Python modes passed 24,375 independently enumerated controls. No changes to existing problem endpoints or upstream APIs.

References: Hugo Steinhaus, *Mathematical Snapshots*, third American edition (1969), chapter 1; Leo Moser's polygon extension. This package credits the notation and isolates the elementary saturation and fixed-point mechanism rather than claiming discovery of the notation or a new mathematical priority.
