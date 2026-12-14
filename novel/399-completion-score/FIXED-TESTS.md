# The obstruction extends to every fixed pair test

**Status.** Written proof with exact rational checks in [fixed.py](fixed.py). This extends the distance argument in [PROOF.md](PROOF.md). It depends on the same local coefficient table and the same random ensemble. The final finite dichotomy is formalized in FixedTest.lean. [The adaptive extension](ADAPTIVE.md) also allows a linear budget of block inspections. The type estimates and orbit argument remain written mathematics.

## The claim

Fix any assignment of degrees 2 and 3 to the m variables, with total D divisible by 14. Independently of the subsequent wiring and slot permutations, choose **any relation on ordered pairs of the original nine-symbol words**. Calling a pair close means it lies in this relation. The relation can see both words in full, the degree assignment and m. It need not respect symmetry, monotonicity, or distance. Randomizing the relation independently is allowed.

Keep the normalization in the main proof. Let N₂ count ordered close pairs of distinct retained words. For clarity let N₃ count ordered bad triples of distinct retained words with none of the six ordered pairs close. A convention testing only the three forward pairs can only increase this second count. Write bⱼ = E[Nⱼ] / (E|S|)ʲ.

For G = 1.162583219 and every sufficiently large feasible m, uniformly over the choices above,

$$
\max\{G^{4m} b_2,\ G^{8m} b_3\}\ \ge\ \exp(10^{-9}m).
$$

This rules out making both normalized first-moment losses small at G with any such preselected pair test. It gives no upper bound on trifferent code size. A test that can see the sampled wiring, slot permutations or retained set is outside the claim. In particular the construction at 1.162585135 scores the transformed local views.

## Exact matching of pair projections

Refine the two triple rows of PROOF.md at the new pivot U = 2.709071697. Take q proportional to the local coefficient times the monomial with weights w. Here are the exact weights and probabilities at U in units of 10⁻¹². Use the slot balance equation of PROOF.md to determine the degree-three probabilities. At the outer endpoint use the common slot distribution h in both degree groups.

| Outer endpoint | w | Degree-two probabilities |
|---|---|---|
| 2 | 1000000000000, 714394468542 (×3) | 57104900569, 314298366477 (×3) |
| 3 | 1000000000000, 939752879512, 476973463079 (×2) | 65158898838, 486766339888, 224037380637 (×2) |

In the following notation the triple states are all equal, B₁₂, B₁₃ and B₂₃ in this order. For each choice of the equal pair i among 12, 13, 23, project its variable distribution in degree d to the two states with unequal mass

$$
r_{d,i}=1-p_{d,0}-p_{d,i}.
$$

The corresponding slot mismatch fraction is zᵢ = 1 − h₀ − hᵢ. Use the projected probabilities for a separate **pair witness**. This witness needs the same variable-state counts as the projected pair, while its local block distribution can change.

For the pair table let Cⱼ be the local coefficient at j mismatches. All 15 entries are positive. Use the distribution proportional to Cⱼ times xʲ. The mean mismatch fraction increases continuously from 0 to 8/9 for x in [0,1]. On the interior the derivative with respect to log x is the variance of j divided by 14. The checker brackets zᵢ at adjacent multiples of 10⁻¹² and mixes the two distributions by a rational weight so their mean fraction is exactly zᵢ. This constructs a fixed, full-support pair distribution for each triple row and each projection. The code checks the two degree projections at U and the common distribution at the outer endpoint, as well as positivity, normalization, support and both rate margins.

The table gives lower bounds for the exponent Bⱼ from the main proof, in units of 10⁻⁹, rounded down. All comparisons are rational. The two equal entries in the upper range have separate checks.

| Average degree | Type | At U | At outer endpoint |
|---|---|---:|---:|
| 2 to U | Triple | 7 | 5,682,058 |
| 2 to U | Each pair | 379,815,330 | 374,840,813 |
| U to 3 | Triple | 7 | 8,791,700 |
| U to 3 | Pair 12 | 3 | 1,108,007 |
| U to 3 | Pairs 13 and 23 | 515,915,742 | 519,839,303 |

Interpolation of the degree-group masses preserves all the projection equalities. Concavity of the entropy perspective and the affine terms give Bⱼ > 3 × 10⁻⁹ throughout. For integer types round the **triple** state counts within each degree group first. Use their exact projections for the three pair counts. The errors in all counts are bounded independently of m. Round the block histograms separately and repair each slot total by the unit transfers of PROOF.md. All four distributions have full support. This leaves the projection identities exact. At least one degree group has size at least m/2, ensuring distinctness for large m.

Consequently each unrestricted witness contributes at least exp(2 × 10⁻⁹ m) to its respective scaled first moment for all sufficiently large feasible m. Here unrestricted means before imposing the close or far filter. The estimate is uniform by continuity of entropy on the finite simplices and the polynomial factors in the multinomial estimates.

## Why a test on the full words cannot evade the count

For a fixed witness type, weight each ordered tuple of original words by the probability of its retention with that type. Normalize those weights to a probability law. The pair witness law and the corresponding two-row marginal of the triple witness law are **the same uniform law** on ordered pairs with the prescribed mismatch counts in each degree group.

To see this, permute the variable indices within each degree class and independently permute the nine labels at each variable. These actions preserve both the equality-state totals and the ensemble. Reindex the shuffled copies and compose the slot permutations with the inverse label permutations at their inputs. This measure-preserving bijection leaves every transformed local word unchanged. The action is transitive on ordered pairs with the prescribed mismatch counts. First line up the mismatch positions within each group. Then carry the two labels at each index to their targets by a single permutation. Both witness laws are therefore uniform on the same orbit, including for the reversed orientation. This reasoning averages over sampled systems with their tuple counts. It does not presume uniformity within an individual retained set.

For each of the six orientations let α be the fraction of its orbit marked close. If any α is at least 1/12, that pair witness contributes at least 1/12 of its unrestricted mass to the scaled pair count. Otherwise a union bound in the triple witness law leaves at least half of its mass with no close ordered pair. Either way the larger scaled loss is at least exp(2 × 10⁻⁹ m) / 12. This gives the claim for deterministic relations. For an independent random relation, condition first, then average the **sum** of the two nonnegative scaled losses. Passing to their maximum costs at most one further factor of two, absorbed by the same exponential slack.

## Finite dichotomy in Lean

[FixedTest.lean](FixedTest.lean) proves a sharper finite inequality. Model the unrestricted triple law by a finite list with repetitions and the six orientations by six Boolean tests on its elements. For each test, take a nonempty pair list whose flagged proportion equals the corresponding triple marginal, expressed by cross multiplication. Then either at least a seventh of the triple list survives all six tests or a seventh of some pair list is flagged. The proof counts a union by the sum of its six incidences and allows different list lengths for the pair laws.

These integer lists are available here because all sampling spaces are finite and the normalized counting measures are rational. Equality of the relevant proportions comes from the orbit argument above. The Lean theorem takes this equality as a hypothesis. The weaker 1/12 estimate already suffices for the exponential conclusion.
