# Sampling the unrestricted residual in Erdős 539

[Lean theorem](Solution.lean) · [Independent question](Challenge.lean) · [Arithmetic product](Tensor.lean)

Write E(n) = log h(n) − (log n)/2 and R(n)=E(n)/√log n. The theorem uses the literal Formal Conjectures definition including zero. All logs are natural.

**Uniform forward estimate.** For m ≥ n ≥ 1, D = 25000000000004,

    E(m) ≤ E(n) + D/2 + 0.76478 √(log(m/n)+D).

**Sampling theorem.** Suppose a(n) ≤ n ≤ b(n) eventually and both log a(n)/log n and log b(n)/log n tend to 1, with both samples diverging. For any real c, convergence R(n) → c is equivalent to convergence to c on both samples. No restriction on the number of prime factors occurs.

In particular one may use just one increasing grid with log N(k+1)/log N(k) → 1, bracketing n by its two neighbors. This includes N(k)=2^(512 k²), the population law in the [restricted oscillation proof](https://github.com/Svyable/500/tree/96ac2da5c1ccf6e27eaca06d4713e1238219c8ab). The theorem requires the **unrestricted** values on that grid. The two special phases there alone have gaps too large.

## Proof

Choose sets attaining h(n) and h(k). Delete zero, replacing a singleton by {1} when necessary. At least half of each population remains. Take prime valuations, concatenate vectors in disjoint coordinate blocks and reassign distinct primes. The new cofactor labels belong to the product of the old label sets. Thus h(m) ≤ h(n)h(k) whenever 4m ≤ nk. This also explains the factor four in this zero-inclusive argument.

Take k=ceil(exp(D−1)m/n). Then k clears the cutoff of the prior variable-width bound, log k ≤ log(m/n)+D and nk ≥ 4m. Taking logs gives the estimate. Apply it from a(n) to n and from n to b(n), normalizing both by √log n. The two error terms vanish. This proves the squeeze without assuming continuity in the reverse direction.

## A Tauberian consequence on paper

For any increasing grid as above with log N(k) asymptotic to A k^p for A,p>0, convergence of the ordinary Cesàro averages of R(N(k)) to c is also equivalent to the full limit. To see this, fix 0<η<1/2. The forward estimate on i in [(1−η)k,k] gives

    R(N(k)) ≤ R(N(i)) √(log N(i)/log N(k))
               + 0.76478 √(1−log N(i)/log N(k)+D/log N(k)) + D/(2√log N(k)).

The residual is bounded by the elementary square-root lower bound and the quoted upper bound. The elementary bound follows by fixing one positive pivot, since the reduced numerator and denominator recover the other positive point, giving h(n)^2 ≥ n−1. Average over the interval. Its mean tends to c by differencing prefix sums. The limsup of the error in replacing the square-root multiplier by 1 is at most sup|R| times 1−(1−η)^(p/2). The remaining limsup error is at most 0.76478 √(1−(1−η)^p). For the lower bound use i in [k,(1+η)k] and apply the same forward estimate from k to i, dividing by √log N(k). Let η decrease to zero. Now apply the sampling theorem. The converse follows by ordinary averaging.

Equivalently it suffices to establish existence of the mean of the unrestricted residual at 2^k. This mean is **not** established here.

## Why this leaves a genuine gap

The explicit upper bound for unrestricted h at n=2^(512d²) gives (log₂ h(n)−256d²)/d ≤ 0.76478 √(512/log 2) < 21 for large d. The previously proved restricted high phase is at least 142. Even the restricted low phase is at least 126 for large d by the uniform lower estimate and the dyadic supporting line. Thus neither restricted phase transfers directly.

Even monotonicity, submultiplicativity and square-root-log bounds alone cannot decide convergence. For x>0 let f(x)=√x (1/2 + sin(log x)/32) and f(0)=0. Its derivative is positive and its second derivative is x^(−3/2)(−1/8−5 sin(log x)/128)<0. Concavity implies subadditivity. The increasing integer function ceil(√n exp(f(log n))) is submultiplicative, yet its normalized residual has distinct subsequential limits by sampling n near exp(exp(π/2+2πj)) and exp(exp(3π/2+2πj)). This is a counterexample to that inference only.

## Sources and verification

- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/539.lean).
- [Variable-width upper source](https://github.com/Svyable/500/tree/ff6c511008d8de5a67429be5f0d1838e384b1f5c), including the construction based on [Schmitt et al., Appendix A](https://arxiv.org/abs/2607.09474v1).
- [Valuation code](https://github.com/Svyable/500/blob/97773622a0a88217ba2a89244c603592f5014628/SharpNumber.lean) adapted from Jaime Nistal's [logarithmic correction work](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale). The prime-coordinate correspondence already appears in Granville and Roesler, [The Set of Differences of a Given Set](https://doi.org/10.2307/2589556).

Run bash ci.sh. The only question stub is isolated in Challenge.lean. The comparison mutates the transfer coefficient to 1/2 as a statement mismatch check. Historical priority is unassessed. The grid examples, averaging corollary and discussion of failed inferences are paper deductions.
