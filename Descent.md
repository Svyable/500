# An obstruction to convergence in the unrestricted cofactor problem

[Lean proof](Descent.lean) · [Comparator question](https://github.com/Svyable/500/blob/d3cd22041692c3247c020a748d72eca0148df4b6/Challenge.lean) · [Verification](ci.sh)

Use the zero-inclusive Formal Conjectures convention for h(n). For any n-point set A of natural numbers let Q be its number of distinct reduced numerators and r the number of distinct positive rational quotients of its nonzero elements, represented as reduced pairs. Write

    E(A) = log Q − (log n)/2,    S(A) = E(A)/√log n,
    R(n) = (log h(n) − (log n)/2)/√log n.

Fix 0 ≤ a < √2−1. Call a set rich if

    81r ≥ n (Q²/n)^a.

**Theorem (Erdos539.unrestricted_descent).** For log n ≥ 12000000^8+1 every A has a rich replacement B of size m ≥ n with S(B) ≤ S(A). If A fails the test one can take m ≥ n² and √2 S(B) ≤ (1+a) S(A).

Thus for each tail starting above the cutoff, its unrestricted residual infimum is unchanged when testing only rich sets. Lean compares all real lower bounds on the tail. In particular an exact minimizer failing the test forces some m ≥ n² with

    R(n) − R(m) ≥ (√2−1−a)/(9√2).

If the residual converges, every exact minimizer eventually passes the test for each fixed a. This implication also holds for asymptotically minimizing sets whose scores approach the liminf along any sequence tending to infinity. On paper, taking a up to √2−1 gives

    liminf log(r/n) / log(Q²/n) ≥ √2−1

along those sequences, since the denominator tends to infinity by the established 1/9 bound. Neither that bound on ratios nor its converse settles convergence. In particular the proof has no upper bound on the next population close enough to return to the original population.

## Proof

Delete zero and take the prime valuations F of the remaining t ≥ n/2 elements. The coordinatewise positive differences have at most Q labels and ordinary differences at most r, since a reduced pair determines the signed valuation difference. Also 1 ≤ r ≤ Q².

Set K=floor(4Q²/r)+1. Form the separated suspension of F with itself. Its points are (j, x+jM, y−jM) for 0 ≤ j < K and x,y in F, with the same shift in every coordinate and M greater than all coordinate diameters. Shift to nonnegative coordinates and encode on distinct primes. This yields a positive integer set T of size m=Kt² ≥ n² Q²/r ≥ n². Within a level there are at most Q² numerator labels. Between levels just one block survives and its value is determined by the gap and an ordinary difference. Thus there are at most Q²+2(K−1)r ≤ 9Q² labels in total. Consequently

    E(T) ≤ E(A) + (log(r/n))/2 + log 9.

Failure of the test implies E(T) ≤ (1+a)E(A). The size inequality gives √2 S(T) ≤ (1+a)S(A). Iteration terminates because every score is at least 1/9, and each failed test decreases √2 times the score by at least (√2−1−a)/9.

The test is nonvacuous. A geometric progression has Q=n and r=2n−1, so it fails for large n and any fixed positive a. Conversely n distinct primes have Q=n+1 and r=n(n−1)+1, so they pass for large n. These examples are not asserted to minimize Q.

## Attribution and scope

The new argument couples two existing mechanisms by choosing the number of suspension levels from the actual quotient count. Historical priority is unassessed.

- [Granville and Roesler](https://doi.org/10.2307/2589556) for prime coordinates. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/539.lean) for the arithmetic definition.
- [Schmitt et al., Appendix A](https://arxiv.org/abs/2607.09474v1) for separated suspension. Gadget and Bridge from [the upper development](https://github.com/Svyable/500/tree/ff6c511008d8de5a67429be5f0d1838e384b1f5c).
- [Jaime Nistal](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale) for the lower-bound machinery. Sharp and Improved modules retained from [the support-slicing proof](https://github.com/Svyable/500/tree/97773622a0a88217ba2a89244c603592f5014628), which improved the constant to 1/9 via projection by support and a tighter induction.

Run bash ci.sh. The isolated Challenge stub is never imported by the solution. The altered Comparator question changes the admissible parameter range. The asymptotic implications and examples above are paper deductions from the finite result. No resolution of the residual limit is claimed.
