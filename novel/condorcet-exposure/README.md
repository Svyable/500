# The 43-unit allowance for eight candidates

The question here is the 10/19 top-two guarantee in [the ProofAtlas discussion](https://www.proofatlas.ai/collaboration/condorcet-winning-sets-equality-overthrow/). The model and the sharp example come from that discussion and the earlier work in [#268](https://github.com/Svyable/500/pull/268). This does not settle the general problem of full rankings.

Each ballot gives two distinct names in order. Against outsider c, a triple wins the ballot exactly when it includes the first name, or it includes the second and c is not first. This is the guaranteed count over all completions. Every ballot touches 36 triples. An outsider can remove only ballots it leads whose second name was selected. Thus an aggregate upper bound of 124N/19 on the sum of the worst losses over the 56 triples is sufficient. This is the first theorem.

## A second count

Choose any three names as A, relabelled 0, 1, 2. The other five are B. Weight each triple with one A by 4 and each with two A by 11. The 30 and 15 respective triples have total weight 285. Against every A-outsider count a ballot starting in A only when its first name is selected. Count ballots starting in B whenever touched.

| Ballot | One A, out of 30 | Two A, out of 15 | Weighted count |
|---|---:|---:|---:|
| A first | 10 | 10 | 150 |
| B to B | 21 | 6 | 150 |
| B to A | 18 | 11 | 193 |

Thus a single mixed triple gets at least (150N + 43R)/285 against every A-outsider, with R the B-to-A count. For other outsiders, let g(S) be the largest positive shortfall of their score below this conservative count, or zero. If the weighted sum of g is at most 43R, an averaging argument still gives 10/19 against *all* outsiders. Consequently a counterexample must violate that budget in every relabelling. Neither the aggregate nor the pooled hypothesis has been proved universal.

## Independent falsification attempts

The full MILP uses all 56 ordered weights. Its degree ordering is a relabelling. Each triple needs at least one challenger, with big-M one valid after normalization. In a 120-second run the incumbent was about 0.57559 and the dual lower bound 0.375. This is inconclusive. The cyclic triangle plus arbitrary five-block search returned 0.5263157894736843 at both bounds. This floating-point result suggests testing the unequal five-block case next. Neither search is part of the proof. Run with SciPy 1.17.0.

For the Lean proof run `lean +leanprover/lean4:v4.36.0 Exposure.lean`. The exposure table is checked by kernel reduction. There is no solver or Mathlib dependency. The coefficients are an elementary counting construction. No claim of priority is made.

## Integer refinement and its limit

Let Q be the weighted sum of the five-side shortfalls above. For every profile, `universal` finds a mixed triple scoring at least (150N + 43R − Q)/285 against every outsider. Since scores are integers, it suffices that the numerator strictly exceed 285 floor((10N−1)/19). The eight-cycle has Q = 68 and R = 1 under consecutive labels. Here 1175 > 1140 so the rounded test works despite missing the real-valued sufficient condition by 25.

The independent `audit.py` checks all 56 choices of A. On the eight-cycle with arc multiplicities 6,6,5,5,5,5,5,5 the best rounded test still falls short by 95 and even the plain average falls short of the integer cutoff. The best triple actually scores 26 out of 42. This primitive example rules out proving the conjecture by just choosing a better relabelling in either test. It does not refute 10/19. The 19-vote sharp example passes the rounded test exactly at a guaranteed score of 10.

## A neighborhood of the sharp example

The robustness theorem allows g layers of the 19-voter construction, each with its own ten orientations on the five side, plus up to g completely arbitrary extra top-two ballots. This allows both cross-block votes and unequal pair totals. Each mixed triple has one unit of slack per layer against every five-side outsider, even when that outsider gets its preferred orientations. An added ballot can cost at most one unit. The pooled theorem therefore applies with zero residual shortfall. The statement represents profiles in layer order, which is immaterial to the vote totals. This is an addition result, with no assertion about replacing g original ballots or optimality of the radius.

## Giving a strong challenger a seat

The stronger result `robust_nineteen` permits E extra ballots whenever 5E ≤ 19g. Five layers now absorb 19 arbitrary additions. The statement includes crossed ballots, and it requires no hypothesis on five-side pair totals in the additions. No optimality claim for this radius.

Apply the following argument only to the E new reports. If no B candidate leads more than g of them, the original 45-team average supplies a mixed triple with at least 10E/19 secure votes. A B challenger can spoil at most g of those votes.

Otherwise give such a candidate c a seat. Exactly 15 mixed teams contain c. Every ballot led by c is secure in all 15. Each other valid ballot is secure in at least six. For m ballots led by c, the average is at least (6E + 9m)/15. This reaches 10E/19 as soon as 19m ≥ 4E. Here m > g and 19g ≥ 5E. Against B the selected triple keeps at least m votes, so m + g suffices.

Each underlying sharp layer contributes ten secure votes against A and at least eleven against B. This pays the allowance in both cases. The separate lemma `give_seat` uses only the 4/19 mass condition. The validity assumption matters since the six-count fails for a repeated B name.

## Two guaranteed seats

The new bound is 4E ≤ 19g. First work only on the E extra ballots, with a deficit allowance of g against the five-side B. The original layers pay that allowance.

Take the largest B first-choice count m, held by c. If m ≤ g the original average works. Otherwise reserve c using the fifteen-team lemma. If this fails, a different B candidate d leads more than g ballots. Write q for that count. Compare the secure-count sum U over the 30 one-A two-B teams with the sum V over the three completions of c,d. Each ballot contributes at least 21 to U+11V, rising to at least 51 when it starts with c or d. Thus

    U + 11V ≥ 21E + 30(m+q).

If 19V ≥ 30E, a completion wins against A. Against B it keeps m+q first choices and can use the allowance. Otherwise 19U exceeds 30(10E + 19m − 19g), so a one-A team meets the goal even after the largest possible first-choice loss. The audit checks all 1,120 distinct ordered-pair and ballot combinations.

## A prescribed seat on arbitrary profiles

Let c lead m of N reports. The 21 teams containing c have total touched count 11N+10m+10b, where b counts second-place reports of c. For an integer k with 63k < 22N+41m, at least one of these teams scores more than k against every outsider.

To see this, first check whether c and two other first-choice counts sum above k. Otherwise any two of the remaining counts sum to at most k−m. At most one other candidate d exceeds half of that remainder. With none, the mean proves the claim. With one, let r be its count and t = k−m−r. All other losses are bounded by t. Each d-led ballot spoils at most five teams unless it ends at c, when it can spoil fifteen. Charge t or the actual d loss, whichever is larger. If at most ten teams use the larger loss, the bill is at most 10r + 11t. Otherwise it is at most 5r + 10b + 10t. Both are at most 21(k−m)/2 + 10b. Subtract and average.

Thus 779m ≥ 212N suffices for a 10/19 committee including c. This is a sufficient threshold. The trial family with g copies of a 15-ballot profile on the other seven names and m reports (7,0) permits seat 7 at 10/19 exactly for m ≥ 4g. An unrestricted choice of seats always succeeds on that family. It rules out universal prescribed-seat thresholds below 4/19 and leaves the interval up to 212/779 unresolved. It is not a counterexample to the unrestricted target.

## Numerical stress test

The independent `alternate.py` script alternates worst-challenger selection and linear optimization on all 56 directed ballot weights. Its 600 seeded starts include profiles close to the sharp family and profiles drawn from the whole simplex. The smallest score observed in this run was 0.5263157894736912. There was no strictly better counterexample after checking improved incumbents with integer weights. This search is local. Its failure to beat 10/19 does not establish a lower bound. Only the standard-library integer checks in audit.py and the Lean kernel replay enter CI.
