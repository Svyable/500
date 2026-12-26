# Reachable-error budget attack

**Mechanism.** Replace an aggregate error upper bound by an exact feasible set. Prove the tariff's converse with a joint allocation, then ask whether the original endpoint target intersects that set. Check empty, zero-budget and correlation boundaries. Never transport a Minkowski-sum certificate across coupled corrections without verifying independent realizability.

For finite stage radii r_i ≥ 0 in a real normed vector space, independent corrections e_i with ‖e_i‖ ≤ r_i have total reachable set exactly the closed ball of radius R = Σ_i r_i. For any target x in that ball and R > 0, choose e_i = (r_i/R) • x. If R = 0 then x = 0, and choose all zero. In particular, a target set L is reachable from t iff some y ∈ L satisfies ‖y−t‖ ≤ R. For integer L in real turn coordinates this gives the exact circle-return budget with unequal radii.

**Falsifier.** Independent unit budgets for two real corrections can attain total one. Imposing e₂ = −e₁ makes total one impossible with the same marginal budgets. This is a joint-feasibility condition, not a stochastic independence assumption.

**Verification and scope.** `ReachableError.lean` is a classical normed-space argument with no novelty claim or application to a physical device. It includes zero/empty controls and the actual unequal-radius integer-return witness.
