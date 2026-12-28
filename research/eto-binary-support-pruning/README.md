# Exact binary diagonal-weight pruning test

Source: Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/abs/2612.39031v1), Remark E.2, Proposition 8.18 and Section 8.4. This is a separate elementary finite directional classification, not a proof of the spectral comparison (Ageo).

For a binary tensor on the square, an off-support entry `(i,i′,j,j′)` has signed direction `(i−i′,j−j′)` in the eight nonzero directions of `{-1,0,1}²`. The strict diagonal-weight pruning condition requires weights `a,b∈ℤ` with `a(i−i′)+b(j−j′)>0` at **every** occupied off-support entry. Those entries on the target support have direction zero.

Every feasible weight can be replaced by one of eight pairs with coefficients in `{-2,-1,1,2}`. The 256 possible directional sets are classified exactly by twelve inclusion-minimal obstructions: four opposite pairs and eight triples. Each can be interpreted as a positive signed dependence of two or three directions. In the basis of Remark E.2, the off-support entries `0101` and `1010` in W′₂ have opposite directions. No integral strict diagonal-weight degeneration can remove both while preserving the whole target support. The same obstruction applies to the two nonzero off-support entries of Uδ.

This recognizes the exact failure of a restricted pruning route. It does not forbid non-diagonal basis maps, auxiliary locations, multi-copy restrictions, or other cancellations. Neither the nine-point comparison, nor the equivalence of general asymptotic and arithmetic restriction, nor a new arithmetic conjecture is claimed. The original paper's result and authorship remain distinct.

Independently enumerated all 256 directional sets: 65 pass, 191 fail. There are 12 minimal blockers. The Lean file checks the finite classification and its arbitrary-weight bridge separately; only standard transitive axioms are permitted.

## All positive tensor powers of the two specific hard families

For the actual rational factor Uδ with nonzero δ, the exact coefficient on the product alphabet is the coordinatewise product of the base coefficients. Its nonvanishing support contains every (u,v,u,v) for product labels u,v. Distinct labels produce opposite defects under exchanging u,v. Consequently, even arbitrary integer weights on labels of the whole product alphabet cannot eliminate every non-target term while preserving the target diagonal. Restriction to a common set of labels retains only target-diagonal support iff that set is subsingleton. In particular, neither of the two restricted pruning methods in Remark E.2 settles the W′₂ and nonzero Uδ families by taking tensor powers and retaining a large common alphabet. This says nothing about non-diagonal maps, extraction with auxiliary locations, different restrictions on each leg, or general spectral witnesses.

The support-table controls were also lifted to all 4,096 actual binary off-support occupancy patterns (321 feasible and 3,775 blocked), and the bounded-weight replacement independently checked for all 40,401 integer pairs in [-100,100]².


## Separate alphabet deletion and the binary adder channel

Let S,T be possibly different codebooks of binary words of length n, retained simultaneously on both ends of each respective target-diagonal pair. The exact support condition on (i,i′,j,j′) is coordinatewise i+j′=i′+j. Thus defect-free deletion is equivalent to injectivity of the ternary coordinatewise addition map S×T→{0,1,2}^n. Its image gives the cardinal bound |S|·|T|≤3^n, exponentially smaller than 4^n. In particular, distinct codebooks cannot both retain asymptotically full rates under this restricted deletion strategy. This is the classical uniquely decodable binary adder channel; the elementary upper bound is not asserted sharp. An independent exhaustive check over 65,808 codebook pairs with n=1,2,3 verified equivalence and bounds (maximum products 2,6,14). No general tensor restriction or spectral comparison follows.
