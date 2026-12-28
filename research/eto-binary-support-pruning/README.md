# Exact binary diagonal-weight pruning test

Source: Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/abs/2612.39031v1), Remark E.2, Proposition 8.18 and Section 8.4. This is a separate elementary finite directional classification, not a proof of the spectral comparison (Ageo).

For a binary tensor on the square, an off-support entry `(i,i′,j,j′)` has signed direction `(i−i′,j−j′)` in the eight nonzero directions of `{-1,0,1}²`. The strict diagonal-weight pruning condition requires weights `a,b∈ℤ` with `a(i−i′)+b(j−j′)>0` at **every** occupied off-support entry. Those entries on the target support have direction zero.

Every feasible weight can be replaced by one of eight pairs with coefficients in `{-2,-1,1,2}`. The 256 possible directional sets are classified exactly by twelve inclusion-minimal obstructions: four opposite pairs and eight triples. Each can be interpreted as a positive signed dependence of two or three directions. In the basis of Remark E.2, the off-support entries `0101` and `1010` in W′₂ have opposite directions. No integral strict diagonal-weight degeneration can remove both while preserving the whole target support. The same obstruction applies to the two nonzero off-support entries of Uδ.

This recognizes the exact failure of a restricted pruning route. It does not forbid non-diagonal basis maps, auxiliary locations, multi-copy restrictions, or other cancellations. Neither the nine-point comparison, nor the equivalence of general asymptotic and arithmetic restriction, nor a new arithmetic conjecture is claimed. The original paper's result and authorship remain distinct.

Independently enumerated all 256 directional sets: 65 pass, 191 fail. There are 12 minimal blockers. The Lean file checks the finite classification and its arbitrary-weight bridge separately; only standard transitive axioms are permitted.
