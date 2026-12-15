# Second-slice cancellation removes the sign exception

Stacked directly on the certified PR #64 (5859a1ac10651af8fd7602f8ab731f9d224c3156), not on the independently repaired parity branch.

For any prime p≥5 and n=p+1, any field of characteristic p, every flat normalized transition B (with B(x,i)Y(i,x)=1 and Y=B⁻¹) has at least 2n nonzero signed completion scores. The intended game endpoint tolerates 2n−1 entire second permutations vetoed before the player chooses; subsequent rows are fully adaptive.

Proof: if fewer than 2n supported permutations exist, the certified rigidity forces all cross ratios ±1 and W=−2M. The exact two-position formula then vanishes for every distinct pair of labels. The new sum identity transfers this to actual signed scores filtered by both prescriptions; repeated labels are impossible for a permutation. Each occupied one-position fiber sums to zero and contains a distinct second support point. Those two permutations differ in another slot. Their two-position fibers are disjoint and each sums to zero, so each contains at least two supported permutations. Thus each occupied one-position fiber has ≥4 support points. A support size below 2n forces at least two missing labels in every slot. The certified local packet rules out two missing labels in the sign regime. Contradiction.

This replaces the mod-four restriction with a uniform cancellation argument, while preserving the independent mod-four work. Stronger sign-sector candidate: ≥4(n−1) support. If W=−2M, each occupied fiber has at least four points and at most one label is absent. If W≠−2M, the symmetric signed two-position formula is nonzero for every ordered distinct pair, and the actual selection theorem realizes each pair. This gives n(n−1) support, hence at least 4(n−1). Nonflat inputs keep the established 2n−4 result. No claim of priority, general matroid resolution or registry readiness before exact-head kernel replay.

## Sharp cancellation control

On six labels use all eight products of the three disjoint transpositions (0 1), (2 3), (4 5), weighted by (-1) to the number of swaps. Prescribing at most two slots fixes at most two bits, so all one- and two-position sums cancel. Each occupied one-position fiber has exactly four support points; every slot omits four labels. An independent integer check of all 36 first slices and 1080 second slices passed. This demonstrates that the constant four in the generic fiber lemma is sharp and that the Rota-specific local packet cannot be dropped from the final global bound.
