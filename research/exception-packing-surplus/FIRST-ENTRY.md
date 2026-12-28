# First-entry antichain capacity

Inspired by Christopher D. Long, [Sharp reciprocal antichain bounds for Collatz first-entry trees, §1 and Theorems 1.1–1.2](https://hexagonmath.org/pdf/2612.09277v1). Independently implemented finite deterministic stopped-path abstraction; no donor code copied and no claim of Long's analytic theorem or Collatz closure.

If finite stopped paths are acyclic (strict rank descent off fixed points suffices), descendant supports exactly turn comparability into overlap. Introduce each vertex as an atom, including zero-mass internal atoms, so unary ancestry cannot silently identify two choices with unequal rewards. For nonnegative mass carried by leaves, whose rewards equal their mass, import the previously verified finite disjoint-packing exact maximum theorem. Synthetic singleton options at internal atoms carry zero mass/reward and can be erased after optimization. The result is an exact attained maximum, total leaf mass plus maximal positive excess on a genuine path antichain.

The only #460 consumer is the actual finite anchored n=5 offset test. The rejected offset 3 points to selected offset 1 (gcd(2,4)>1). Their descendant sets overlap. The owner's reciprocal reward 1 exceeds terminal mass 1/3 by 2/3. The antichain maximum 7/4 is strictly smaller than the all-offset sum 25/12. This is a concrete failure of adding reciprocal mass across comparable layers; it supplies neither a uniform conserved source measure nor pointwise divergence. The exact live offset specification in Svyable/erdos-460/ProblemSpec.lean (offset_selected_iff) is the source of this finite test.

No change to the prior exception-packing proof; source child only.
