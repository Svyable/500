# A better lower bound for trifferent codes

A ternary code is trifferent if every three distinct words have a coordinate at which all three symbols occur. Let T(n) be the largest size of such a code of length n.

**Claim.** The following bound follows from the finite certificates supplied with this note and the counting argument below.

$$T(n) = \Omega(1.162585135^{\,n}).$$

The gain over the November 2026 lower bound is small but exponential. In bits per coordinate the guaranteed rate increases from 0.21732875 to 0.21733636, rounding down. The exact rate remains open. The upper bound is unchanged.

## Two changes to the construction

| Construction | Lower base | What changes |
|---|---|---|
| Bhandari–Khetan [1] | 1.162579 | Overlapping local constraints |
| Direct certificate | 1.162583217 | Degree proportions and degree-weighted distance |
| Scored certificate | 1.162585135 | Pair test uses local completions |

The starting point is the random wiring, nine-symbol alphabet, multiplicity rule and alteration argument in [1, §2]. The direct certificate can be checked without the new pair statistic. The second test uses information that Hamming distance discards.

## Two pairs at the same distance

A local word uses nine symbols with multiplicities 4, 3 and seven 1s. Fix the word X below. For each Y, count local words Z for which no column of (X,Y,Z) has three different labels.

| X | Y | Distance | Completions |
|---|---|---|---|
| 00001112345678 | 11120000436587 | 14 | 560 |
| 00001112345678 | 22340056001782 | 14 | 32 |

In both rows Z must choose one of the two entries in every column. Testing all 16,384 choices in each row gives a factor of 17.5 between the counts. The new test makes a pair more likely to be removed if it admits many weighted completions across the constraints.

**Status.** This is a computer-assisted proof candidate. The local counts and certificate inequalities have been replayed with integer arithmetic. Lean checks the shuffle law, the first moment, finite thinning, alteration and encoding. The full claim awaits independent review. The last two sections prove a limit of distance-based deletion. [The extension](FIXED-TESTS.md) removes the monotonicity and distance-only assumptions.

---

# The random code and the two tests

## Sampling the words

Use an alphabet of nine labels. Let Q be the set of local words described in the opening example. Its size is N = 72 · 14! / (4! 3!) = 43,589,145,600. Use m variables of degrees two and three, with average degree u. There are D = um labelled slots in D/14 blocks. Assign the prescribed copies of the variables to the slots by a uniform shuffle. At each slot apply an independent uniform permutation of the nine labels, shared by all words. Retain a word if every resulting block lies in Q.

Even if two slots read the same variable, their permutations are independent. For the random set S of retained words, the mean size is therefore

$$\bar N = \mathbb{E}|S| = 9^m (N/9^{14})^{D/14}.$$

| Test | m is a multiple of | u | Weights at degrees 2, 3 | Cutoff per variable |
|---|---|---|---|---|
| Direct | 14,000,000,000 | 2709071697/10⁹ | 39, 40 | 14.873214614 |
| Scored | 33,712 | 6527/2408 | 80, 82 | 30.5948674 |

Write the weights as a₂, a₃ and the cutoff as δ. For the scored construction, every 33,712 variables supply 9,758 degree-two and 23,954 degree-three variables, exactly 6,527 blocks.

## A pair test that sees the transformed words

For retained words x,y with transformed local views Xᵦ,Yᵦ, declare them close if

$$F(x,y)=\sum_{i=1}^m a_{d_i}\,\mathbf{1}_{x_i\ne y_i}-\sum_{b=1}^{D/14} k(X_b,Y_b) < \delta m.$$

Take k = 0 for the direct test. For the scored test, put d = dist(X,Y). For each Z in Q forming no rainbow column with X,Y, write b(Z) for the number of columns X = Y ≠ Z. Define

$$R(X,Y)=\frac{1}{20218823048}\left(\frac{442354}{100000}\right)^d\sum_Z\left(\frac{93913}{10^5}\right)^{b(Z)}.$$

With r = 10099225227 / 10¹⁰, take k to be the largest integer with r raised to the power 2k − 1 strictly less than R. The recount checks −200 ≤ k ≤ 200. This symmetric statistic depends only on the local pair. All constants are rational design choices. Their optimality is immaterial to the proof.

The design comes from comparing two tilted laws on a local pair. Under the pair law the weight of a given view is proportional to Wᵈ. Under the bad-triple law, after summing out the last row, its weight is proportional to Yᵈ times the sum of X raised to b(Z). The quotient therefore uses Y/W and X. The chosen parameters approximate this quotient near the asymmetric triple maximizing the loss. The new score has about 50.64 steps per natural-log unit, up from 20. Weighting mismatches differently in the two degree groups lets the test tune the cost of a variable separately from the score on its incident blocks. Only the displayed rational thresholds and the verified inequalities enter the bound.

---

# Counting the two kinds of loss

Let N₂ count ordered close pairs of distinct retained words. Let N₃ count ordered triples of distinct retained words with no rainbow coordinate and all three pairs non-close. Write bⱼ for the expected count divided by the jth power of the mean size. For an upper bound we may drop distinctness after applying the test. Use the following equality states, where Bᵢⱼ means that precisely rows i and j agree.

| Rows | States in order | Probabilities c for free uniform labels | Mismatch I for rows 1, 2 |
|---|---|---|---|
| Pair | Equal, unequal | (1, 8) / 9 | (0, 1) |
| Triple | All equal, B₁₂, B₁₃, B₂₃ | (1, 8, 8, 8) / 81 | (0, 0, 1, 1) |

There are J = 2 or 4 states. The missing probability for triples represents a rainbow. For j independent uniform words of Q, let η be their vector of state counts. Define the local polynomial by summing only outcomes with no rainbow, without renormalizing. For pairs this condition is automatic.

$$A_t(w)=\mathbb{E}_{Q^j}\!\left[\mathbf{1}_{\mathrm{no\ rainbow}}\, t^{-k(X,Y)} \prod_s w_s^{\eta_s}\right],\qquad R_{d,t}(v)=\sum_s c_s^{1-d} t^{a_d I_s} v_s^d.$$

## Why the two factors multiply

Fix a variable state assignment. Each variable contributes cₛ under free uniform labels. Given its state, each transformed slot is uniform on tuples of that state, independently over the slots. Relative to free local labels, conditioning thus divides by cₛ at each of the d copies, leaving the factor cₛ raised to 1 − d. Restricting the free local words to Q costs (N/9¹⁴)ʲ per block, exactly cancelled by the normalization in bⱼ.

Let L count slots by state. Conditional on the variable states the shuffle makes every state sequence of type L equally likely. Its reciprocal count gives the factorial factor below. For close pairs use 0 < t ≤ 1. For triples, relabel the three rows so the B counts decrease in the stated order, and use t ≥ 1. At most six permutations are needed. Non-closeness of pair 1,2 suffices after that relabelling. In either case the factor t raised to F − δm is at least one on the counted event. The local factor of this tilt is already included in A.

Consequently each type contributes at most the following expression, allowing the factor six outside the sum. The tilt t can be chosen separately for each type.

$$t^{-\delta m}\frac{\prod_s L_s!}{D!}\ [w^L]A_t(w)^{D/14}\ [v^L]\prod_{d=2,3}R_{d,t}(v)^{m_d}.$$

Here m₂ = (3 − u)m and m₃ = (u − 2)m. The variable polynomial sums over states with the required slot counts. The block polynomial sums over the corresponding slot sequences. This is the point at which a statistic of transformed local pairs enters the calculation.

---

# From a finite check to every length

Write h = L/D. Bound a coefficient of a nonnegative polynomial by evaluating it at a positive vector and dividing by the corresponding monomial. The reciprocal multinomial factor is at most

$$(D+1)^{J-1}\exp\!\left(D\sum_s h_s\log h_s\right).$$

Indeed the multinomial probability of L at its own proportions is at least (D+1) raised to 1 − J. Expose the counts one at a time. Each conditional binomial is evaluated at its integer mean, a mode, so its mass is at least 1/(D+1). Zero counts cause no problem.

## The inequality checked on each cell

Fix positive vectors w,v, an allowed t and the base g for this test. After multiplying the type bound by g raised to 4m(j − 1), the exponent per variable, apart from polynomial factors, is

$$E_j(h)=\frac{u}{14}\log A_t(w)+\sum_{d=2,3}\frac{m_d}{m}\log R_{d,t}(v)-\delta\log t$$
$$\qquad +u\sum_s h_s\log\frac{h_s}{w_s v_s}+4(j-1)\log g.$$

Take zero times log zero as zero. This is convex in h. The certificates prove Eⱼ < −10⁻⁹ at every vertex of a cover by simplices, using one witness throughout each simplex. The same strict inequality holds inside. There are at most (D+1) raised to J − 1 types. Thus

$$g^{4m(j-1)} b_j \leq 6(D+1)^{2(J-1)} e^{-10^{-9}m}.$$

## Thinning and deletion

Set M = g⁴ᵐ. We have M ≤ N̄ since u/14 ≤ 1/5 and 9⁵N > 9¹⁴ · (1.162585135)²⁰. Keep each retained word independently with probability M/N̄. Delete the first word of every surviving close ordered pair and every surviving far bad ordered triple. The expected number left is at least

$$M-M^2 b_2-M^3 b_3=(1-o(1))M.$$

Encode a label (a,b) over the field of three elements as (a,b,a+b,a+2b). Each pair of distinct labels agrees in just one coordinate. Three distinct labels therefore have a rainbow in at least one of the four coordinates. The surviving code is trifferent of length 4m. For the scored construction these lengths are multiples of 134,848. Padding by fewer than 134,848 fixed coordinates gives the claimed bound for every sufficiently large n.

---

# Reconstructing the local polynomials

Fix X by symmetry. Coordinate and alphabet permutations act transitively on Q and preserve both the counts and k. The scored triple coefficient for a given state vector and k is the number of ordered pairs (Y,Z) with those data divided by N². On the face X = Z one recovers the pair table, dividing the counts instead by N.

## Counting pairs of local views

Make a directed edge Xᵢ → Yᵢ for every position. Mark as special each symbol repeated in X or Y. There are s = 2, 3 or 4 special vertices. Each of the remaining q = 9 − s vertices has one incoming and one outgoing edge. It belongs either to a path between specials or to a cycle containing no special vertex. A path is recorded by its ordered endpoints and number of internal vertices. A direct edge has zero internal vertices.

The two repeated symbols of X are fixed. Up to permutations of its seven singleton symbols, the ordered pair of repeated symbols of Y has seven possible placements. They are (0,1), (1,0), (0,2), (2,0), (1,2), (2,1) and (2,3) when X repeats 0 and 1. Their multiplicities p are 1, 1, 7, 7, 7, 7 and 42. Enumerate unordered lists of paths satisfying the special degrees. Partition the unused ordinary vertices into cycle lengths. With path multiplicities mₑ and cycle counts cₗ, the represented number of Y is

$$\frac{p\,4!\,3!\,q!}{\prod_e m_e!\ \prod_{\ell} \ell^{c_\ell} c_\ell!}.$$

Assign ordinary labels along paths and cycles, and assign outgoing edges to the labelled positions of X. Divide out permutations of identical paths, rotations of cycles and permutations of equal-length cycles. This also accounts for repeated direct edges. The enumeration produces 193,922 classes of total mass N.

## Completing each graph

At a mismatch Z must use one endpoint. Enumerate these choices, pruning a symbol count above four, three symbols used at least twice, or two used at least four times. At each loop every symbol is allowed. Memoize the remaining counts by the multiset of pairs (loops left at a symbol, copies already used in Z). Keep the number of loop agreements and the number of mismatches choosing X, which determine all four state counts. Accept only the target multiplicities.

The integer score comparison uses the full completion polynomial of each class. Pooling all classes gives 33,564 nonzero scored coefficients. Forgetting k reproduces all 680 coefficients of a second recurrence that fills the Y,Z rows one column at a time using their residual histograms. Both give 113,871,752,600,704 ordered completions of the fixed X.

---

# Verification and scope

## Subdivision and numerical margins

The pair domain is the full interval. The sorted triple simplex has vertices (1,0,0,0), (0,1,0,0), (0,½,½,0) and (0,⅓,⅓,⅓). Every split replaces either endpoint of a chosen edge by its midpoint in the two children. Their union is the parent. Each file contains two complete trees with no discarded regions.

| Base | Count | Cells | Vertex checks | Upper bound for E |
|---|---|---|---|---|
| 1.162583217 | Pairs | 26 | 52 | −1.42 × 10⁻⁹ |
| 1.162583217 | Triples | 13,908 | 55,632 | −1.01 × 10⁻⁹ |
| 1.162585135 | Pairs | 24 | 48 | −1.29 × 10⁻⁹ |
| 1.162585135 | Triples | 14,325 | 57,300 | −1.01 × 10⁻⁹ |

Witness coordinates have denominator 10⁹. The verifier rounds t raised to −k upward at scale S = 10²⁸ before summing local coefficients. It evaluates all other polynomial terms by integer arithmetic. Negative log multipliers are handled by using the reciprocal argument. For log x, write x = 2ᵖy with 1 ≤ y < 2 and set z = (y−1)/(y+1). Then

$$\log y = 2\sum_{i=0}^{31}\frac{z^{2i+1}}{2i+1}+\epsilon,\qquad 0\leq\epsilon\leq\frac{2(1/3)^{65}}{65(1-1/9)}.$$

At scale S this tail is less than one unit. Rounding z and its square downward costs less than one and two units respectively. The power error starts below one and remains below four since each update costs at most the old error divided by nine plus three units. Each division adds less than one more unit. A 1,024-unit allowance covers the entire series. For p ≥ 0 add p such allowances for log 2. For p < 0 use its lower approximation.

## What has been checked

Run **bash check.sh** to rebuild the local tables, verify both trees and run seven negative controls. Lean proves exact finite thinning, weighted averaging and deletion for arbitrary outcome-dependent pair tests, encoding, and a numerical thinning inequality. Lean also checks the [shuffle and relabelling counts](Wiring.lean), the fixed-type sum factorization and the [retained-word first moment](LocalMean.lean). The tilted pair and triple estimates, their table enumeration, convexity bound and asymptotic conclusion still require separate verification. No priority claim or external submission is made.

**[1]** S. Bhandari and A. Khetan, *Constructions and Upper Bounds for Trifferent Codes*, arXiv:2611.33212v1 (2026), §2 and Appendix A. The baseline is their Theorem 2.1. https://arxiv.org/abs/2611.33212

---

# A limit of distance-based deletion

**Claim.** Keep Q, the uniform wiring, the degrees 2 and 3, and the normalized expected losses from the counting argument. Let a deterministic test mark a pair close from the counts of mismatches on degree-two and degree-three variables alone. Assume that if it marks a pair close, it also marks every componentwise smaller count vector close. The rule may vary with m and the degree counts. This includes arbitrary nonnegative weights on the two distances.

For G = 1.1625833, every such rule, for every sufficiently large feasible m and every degree mixture, satisfies

$$\max\{G^{4m}b_2,\ G^{8m}b_3\}\ \geq\ \exp(10^{-7}m).$$

Thus the two losses cannot both be negligible at G. The claim concerns this first-moment argument. It gives no upper bound on code size. The scored rule uses the realized local words and escapes the restriction.

## A lower bound from one type

Let C(β) denote the coefficient of a state-count vector β in the unscored local polynomial. Choose a rational probability q over those vectors. Let h be their q-mean divided by 14, and let p₂,p₃ be probability vectors on the states in the degree groups. Set f₂ = 3 − u, f₃ = u − 2. Matching the slot counts requires

$$2 f_2 p_2+3 f_3 p_3=u h.$$

Retain just this type in the expectation, with no tilt. Before the close or far restriction, its exponential rate per variable after normalization and multiplication by the corresponding power of G is

$$B_j = \frac{u}{14}\sum_\beta q_\beta\log\frac{C_\beta}{q_\beta}+u\sum_s h_s\log h_s$$
$$\qquad+\sum_{d=2,3} f_d\sum_s p_{d,s}\log\frac{c_s^{1-d}}{p_{d,s}}+4(j-1)\log G.$$

Indeed the block contribution is the multinomial count for q times the product of the corresponding C coefficients. The two variable groups give their multinomial counts times the state weights. Divide by the multinomial count of slot sequences of type h. These factors follow directly from the shuffle in the counting argument. Stirling’s estimate gives the display up to an error tending to zero. Rounding is handled in the last section.

For each mixture the certificate supplies both a pair type and a bad triple type. After rounding, the pair has at most as many mismatches in each degree group as any pair in the triple. If the pair is close, its contribution appears in b₂. Otherwise all three pairs of the triple are far and its contribution appears in b₃. Both types have positive Bⱼ bounded away from zero.

---

# Four witnesses cover all mixtures

Set U = 2.7091. For each row take q proportional to C(β) times the monomial w raised to β. The table gives w up to a common scale, and p₂ at U. A repeated entry is written with its multiplicity. In the first row p₂ = h. The balance equation in the previous section determines p₃ at U. At the other endpoint set both p vectors to h.

| Range of u | Type | w | p₂ at U |
|---|---|---|---|
| 2 to U | Pair | 1, 0.15 | h |
| 2 to U | Triple | 1, 0.714391213 (×3) | 0.057104926, 0.314298358 (×3) |
| U to 3 | Pair | 1, 0.107529504 | 0.551923, 0.448077 |
| U to 3 | Triple | 1, 0.939751872, 0.4769745 (×2) | 0.06515863, 0.48676337, 0.224039 (×2) |

**Endpoint checks.** The integer log bounds from the verification section applied to reciprocal arguments give lower bounds. In table order the lower bounds for Bⱼ at U, in units of 10⁻⁹, are 193305219, 311, 1533 and 1390. At the outer endpoints they are 178353795, 5682571, 1109044 and 8792005. At U and the outer endpoints the mismatch fraction for each triple pair exceeds that of the pair witness by at least 826 × 10⁻⁹ in each group. The check uses exact rational comparisons.

## Interpolate the masses

Interpolate linearly in u between the endpoints, holding q and h fixed within each row. Interpolate the state masses f₂p₂ and f₃p₃ in each degree group, dividing by the new group fraction when positive. Slot balance and the mismatch inequalities are linear in those masses. Each group entropy contribution is concave in the masses, by concavity of entropy applied with weights proportional to the two endpoint group masses. The rest of Bⱼ is affine. Hence Bⱼ stays above 3 × 10⁻⁷ throughout.

## Realize the types at every large feasible size

Round state counts within each degree group to integers with the correct total and entry errors at most one. In large groups the strict mismatch margins absorb rounding. For groups below a fixed sufficiently large cutoff, put all variables in the equal state for both witnesses. This changes counts by a bounded amount. At least one group grows with m and ensures distinct words.

Round block counts in the same manner. Slot totals now differ by a bounded vector of sum zero. All 15 pair and 680 triple count vectors have positive mass. A unit transfer from state i to state j replaces one block of 14 copies of i by a block with 13 copies of i and one of j. Each reserve grows linearly, so finitely many transfers restore exact balance. The rate error tends uniformly to zero by continuity of entropy on a finite simplex, including zero masses. The claimed weaker margin follows.
