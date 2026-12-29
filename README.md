# Oscillation at square-root dimension

[Orthant.critical_oscillation](Solution.lean) proves the uniform estimates below together with two disjoint finite bounds. Set n(d)=2^(512d²) and write

    B(d) = (log₂ H_d(n(d)) − 256d²) / d.

For EVERY k ≥ 32,

    B(2^k) ≤ 135,       B(3·2^k) ≥ 142.

Lean gives the first inequality by an integer construction and the second for all real configurations. Thus B cannot converge. Both dimensions obey the same exact law d=√(log₂ n / 512). Fixed d is never used to take a population limit here. These populations were chosen to expose the effect with simple finite constants. The constants 135, 142 and 512 are not claimed optimal.

For d=2^k use 8d²(a(d)−1/2) ≤ 2d+2, log₂ 45 ≤ 6 and 128/d ≤ 1. For e=3·2^k the supporting line at t=2^(k+1) gives e(a(e)−1/2) ≥ 9/32. At this population the complete lower loss is at most 2e log 2 since 8(2k+18)(k+3) ≤ 3·2^k for k ≥ 32. Hence the residuals are bounded by 128+1+6 and 144−2 respectively.

# Uniform bounds when dimension grows with population

The new [Orthant.moving_dimension](Solution.lean) strengthens the fixed-dimension result below. For every n,d ≥ 1, with a(d) as below and L=1+floor(log₂ n),

    a(d) log n − d log 2 − 8 log(16L) log(2d) ≤ log H_d(n)
    log H_d(n) ≤ a(d) log n + d log 45 − log 9.

The lower inequality holds for each real set. The upper has integer witnesses of exactly n points. All logarithms without a base are natural.

## How to avoid the doubly exponential loss

[Moving.lean](Moving.lean) uses Nistal's local geometric mean and product inequality, with a different way of choosing the split. Set A(x),B(x) equal to the numbers of forward and backward labels at x. Let M be the maximum of (log A + log B)/2. Keep a class of at least n/L points with A in a single dyadic band. Among its ordered pairs choose a frequent comparison pattern P as in Stars. Take an outgoing star at x and an incoming star at y, each of size at least n/(2^d L).

The projections on P and its complement have sizes at most A(x), B(x) on the first star and B(y), A(y) on the second. **Apply the product inequality twice before averaging.** The two charges on either side add to at most 2M+log 2 because A(x) and A(y) differ by at most a factor of two. This works even when the child exponents are unequal. No agreement of all fibre profiles is needed.

Write R=log(16L), c(d)=d log 2+8R log(2d), and S=a(p)+a(q) for the split d=p+q. The averaged inequalities imply

    M ≥ S(log n−M−d log 2−3R) − c(p) − c(q) − (log 2)/2.

The inequality 4pq ≤ d² gives 2c(d)−c(p)−c(q) ≥ d log 2+8R. Using 1 ≤ S ≤ 2 closes the induction. Empty sides are handled directly. For the upper bound the construction below maintains 1 ≤ C and 9C ≤ 45^d since the parent constant 5AB+2A+2B is at most 9AB for A,B ≥ 1.

## Consequence on paper

For t=2^k ≤ d ≤ 2t, x=d/t, the distance between d(log H_d(n)/log n−1/2) and x(3−x)/8 is bounded for n>1 by

    (k+1)/(2t) + d [d log 45 + 8 log(16L) log(2d)] / log n.

Thus whenever d→∞ and d=o(√log n), the phase curve survives with error o(1). For example take n=ceil(exp(d³)) and let d run through all positive integers. The subsequential limits form [1/4,9/32]. **Nonconvergence at the square-root scale.** Fix C > 32 log 90 and set n_d=ceil(exp(Cd²)). Along d=2^k the limsup of (log H_d(n_d)−(log n_d)/2)/d is at most C/4+log 45. Along d=3·2^(k−1) the liminf is at least 9C/32−log 2. Indeed log n_d/d² tends to C and log(16L) log(2d)/d tends to zero. The second bound exceeds the first by C/32−log 90 > 0. Dividing both by √C gives the same strict separation in the √log n normalization. Equivalently take d(n)=floor(√(log n/C)), which equals d at these populations for large d. No convergence of either individual phase is assumed. Unrestricted Erdős 539 remains open. The earlier proof below is retained for the stronger forward-only fixed-dimensional conclusion.

# A dyadic oscillation in the sharp exponents

[Orthant.dimension_profile](Solution.lean) proves matching bounds in all fixed dimensions and the following uniform estimate for the exponents. For t = 2^k and t ≤ d ≤ 2t,

    0 ≤ 8t²(a(d)−1/2) − (3t−d) ≤ 2(k+1).

Thus, putting x=d/t, the normalized excess d(a(d)−1/2) lies between x(3−x)/8 and x(3−x)/8 + (k+1)/(2t). Its set of subsequential limits is exactly [1/4, 9/32]. Indeed take d=floor(x·2^k) for each fixed x in [1,2]. Powers of two give the lower endpoint and three times powers of two give the upper. This limiting deduction is on paper from the explicit Lean inequality.

**Proof.** Write b(a)=1−1/(2a). For a split with child exponents A,B and parent exponent C=(A+B)/(1+A+B),

    4 b(C) − b(A) − b(B) = (A−B)² / (2AB(A+B)).

Hence 4t² b(a(d)) ≥ 3t−d by induction on k, using the optimizing split and the two child inequalities at t/2. This inequality holds for *all* positive d, including children outside the current interval. The initial cases use a(1)=1 and a(2)=2/3. Now b(a) ≤ 2(a−1/2).

Conversely 4(C−1/2) ≤ (A−1/2)+(B−1/2). Equal splits give a(t) ≤ t/(2t−1). For dimension between 2t and 4t, split off t or 2t so the other child belongs to [t,2t]. In the scaled inequality the pure child costs at most 2 units of error and the other child inherits the previous error. This yields the claimed upper bound.

**Scope.** These are exponents of the actual extremal problem below. The limit first takes population to infinity with dimension held fixed. The constants in the population bounds are not uniform enough to exchange limits or deduce oscillation for the unrestricted arithmetic function.

# Projecting differences onto the positive orthant in every fixed dimension

For a finite set F of real d-vectors put D(F) = {(x−y)⁺ : x,y ∈ F}, taking the positive part coordinatewise. Write H_d(n) for the minimum of |D(F)| over n-point sets in dimension d.

**Theorem.** For every fixed d ≥ 1 and all n ≥ 1,

    c_d n^a(d) ≤ H_d(n) ≤ C_d n^a(d),

where c_d and C_d are positive and the exponents are uniquely specified by

    a(1) = 1,
    a(d) = min { (a(p)+a(q))/(1+a(p)+a(q)) : p,q ≥ 1, p+q=d }.

The upper witnesses can have integer coordinates. In particular H₃(n) has order n^(5/8) and H₄(n) has order n^(4/7), without logarithmic losses. The lower bound holds even for the largest number of distinct positive differences from a single pivot. The Lean endpoint [Orthant.fixed_dimension](Solution.lean) gives both inequalities with a common exponent, the minimization rule and the two specializations. The stronger dimension_profile [independent statement](Challenge.lean) spells out the complete extremal problem without using any implementation definitions.

## Proof

### Lower bound

Use induction on d. For x in F let L_F(x) be the set of (x−y)⁺ with y in F. Put Q=max |L_F(x)|, n=|F|. We prove Q ≥ c_d n^a(d). In one dimension choose the largest x.

**Two projections on the same set.** Set b=4^(2^d) and k=b·2^d. For each coordinate subset P, give x two bits. The first says whether at least n/(kQ) points of F agree with x on P. The second uses its complement. There are at most b profiles, so some profile class E has m ≥ n/b points.

Classify ordered pairs (x,y) of E by P={i : y_i ≤ x_i}. Choose P occurring at least m²/2^d times. Some x has at least m/2^d partners y of this type. Their P-projections take at most Q values since the label from x determines y on P. Thus one such y has at least n/(kQ) points in its P-fibre. Independently some y has at least m/2^d partners x of the same type. The label from y determines x off P, so one such x has a complementary fibre of size at least n/(kQ).

These witnesses may differ. They have the same profile. Hence every point of E has both large fibres in F. Disjointness of fibres gives at most kQ projections of E on each side. If a side is empty then m ≤ kQ, which suffices. Otherwise let the side dimensions be p and q.

**Multiply labels in one direction.** Regard E as a set of pairs (u,v) with X rows and Y columns. Write A=a(p), B=a(q). Rows with size at least m/(2X) contain at least m/2 points. In each such row mark points whose forward label count within that row is at least c_q (m/(4X))^B. At least half the row is marked. Otherwise induction on its unmarked subset supplies a pivot contradicting the definition.

Some column v₀ therefore contains at least m/(4Y) marked points. Apply induction to their row indices U to get u₀ with at least c_p (m/(4Y))^A left labels. Choose one row for each distinct left label. In each chosen row the point at v₀ is marked, so it supplies at least c_q (m/(4X))^B right labels. All these combinations occur from the same pivot (u₀,v₀), and distinct left labels keep the groups disjoint.

Consequently Q ≥ c_p c_q (m/(4Y))^A (m/(4X))^B. Since X,Y ≤ kQ, this yields Q^(1+A+B) ≥ const(d) n^(A+B). Minimize over splits. This proves the lower bound, including arbitrary ties and repeated coordinate values.

### Matching upper bound

Maintain a stronger construction at every real scale N ≥ 1 with at least N integer vectors, at most O_d(N) ordinary differences and at most O_d(N^a(d)) positive differences. In one dimension use consecutive integers.

Take a minimizing split p+q=d. Write A=a(p), B=a(q), a=a(d). Then 1/2<a≤1. Construct the two child sets X,Y at the same scale T=N^(1−a). Choose K=ceil(N^(2a−1)) and an integer M strictly larger than the coordinate diameters of both sets. Use the d-dimensional set

    {(x+jM·1, y−jM·1) : x∈X, y∈Y, 0≤j<K}.

A left coordinate separates levels. This gives K|X||Y| ≥ KT² ≥ N points. Ordinary differences are determined by the signed level gap and one ordinary difference from each child, so there are O_d(KT²)=O_d(N).

Equal levels contribute at most O_d(T^(A+B)) positive differences. Between unequal levels one block vanishes completely and the surviving block is determined by the gap and one ordinary difference. Thus the total is O_d(T^(A+B)+KT)=O_d(N^a), using (1−a)(A+B)=a. Pass to any n points when N=n. The suspension uses no extra coordinate.

### Consequence and remaining gap

Factoring positive integers supported on a fixed set of d primes identifies reduced numerators with these positive differences. Conversely translate the integer witnesses coordinatewise into the nonnegative orthant and exponentiate those primes. Thus the same exponents apply for every fixed prime alphabet. This deduction uses the standard valuation correspondence on paper. The Lean theorem directly addresses the real orthant problem with integer upper witnesses.

In unrestricted Erdős 539 the number of prime coordinates can grow with n. Here the profile bound b is doubly exponential in d. At the dimension scale proportional to √(log n) it loses far too much. The earlier [uniform lower bound](https://github.com/Svyable/500/tree/97773622a0a88217ba2a89244c603592f5014628) still has a different role. This proof does not give the unrestricted asymptotic constant or existence of its limit.

## Attribution

- [Holzman, Lev and Pinchasi, Combinatorics, Probability and Computing 17 (2008), 681–688](https://doi.org/10.1017/S0963548308009139). Their lower bounds are n^(3/5)/6 for d=3 and a constant times n^(6/11)/(log n)^(2/11) for d=4.
- [Jaime Nistal, The logarithmic correction scale in Erdős's cofactor-set problem](https://conjectures.nist.al/papers/erdos539-logarithmic-scale/paper.pdf), Theorem 2 and the local product proof. His exponent d/(2d−1) comes with dimensional and logarithmic losses. SharpCore, SharpPrefix, SharpOneSided, SharpProduct and SharpOrthant are from his [Apache-2.0 source](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale/lean). Forward adapts his marking argument. Stars uses common fibre profiles and two independent stars of the same comparison type.
- [Schmitt et al., Appendix A](https://arxiv.org/abs/2607.09474v1), separated suspension and the valuation correspondence, with [Svyable's implementation](https://github.com/Svyable/500/tree/ff6c511008d8de5a67429be5f0d1838e384b1f5c) for the separation estimate. Here we use different child dimensions and dispense with the level coordinate.
- [Erdős 539](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/539.lean) for the unrestricted problem. Historical priority for the recurrence is unconfirmed.

## Verification

Run bash ci.sh with Lean 4.36.0. It uses warning-fatal compilation, serial kernel replay and exact axiom checks. Challenge is the isolated Comparator question stub. No solution module depends on it. Comparator tests the full statement with no definition holes, runs the default kernel, NanoDa and Con-Ron, and checks rejection after changing the uniform upper base from 45 to 44 in the question. Restoring the original statement must pass.
