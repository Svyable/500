# Erdős #327: matching bounds by cutting on the reduced sum

Written argument for existence and a converging variational formula for both densities. Not Lean-verified, not a numerical evaluation, and no priority claim. Large-scale mean-value estimates are adapted from [Sawin, Lemmas 4–7](https://arxiv.org/pdf/2607.15419); the finite decomposition is related to [Liu's smooth–rough method](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos327.pdf).

Write f_k(N) for the independence number on [1,N] with forbidden edges x+y | kxy, k in {1,2}. If x=du, y=dv with gcd(u,v)=1, the edge condition is u+v | kd. Retain only the edges with u+v ≤ B and call the resulting independence number f_{k,B}(N).

## Exact finite-cut value

Let S_B and R_B be the B-smooth and B-rough integers; include 1 in both. Put D_B=∏_{p≤B}(1−1/p). A retained edge lies inside a single rough-factor class m: u and v are B-smooth. Inside that class, multiplication by m preserves and reflects every retained edge, since u+v is coprime to m. This last assertion is FALSE for unrestricted edges: with B=3 the template pair 2,3 is not an edge for k=1, but the pair 10,15 is.

Let I_{k,B}(s) be the exact independent-set maximum in the truncated graph on the smooth integers ≤s. Let ΔI(s)=I(s)−I(s⁻), where s⁻ is the preceding smooth integer and I(0)=0. Then
```
f_{k,B}(N) = Σ_{m∈R_B, m≤N} I_{k,B}(⌊N/m⌋),
C_{k,B} := lim_N f_{k,B}(N)/N = D_B Σ_{s∈S_B} ΔI(s)/s.
```
The first equality is disjoint graph decomposition. For the second, reverse the sum, count rough integers periodically for each fixed s, and dominate by 1/s since ΔI∈{0,1}. The sum of 1/s over S_B equals 1/D_B, so this also gives an explicit remainder bound for evaluating C_{k,B} at fixed B. The C_{k,B} decrease in B. Finite control: exact MIS on the full truncated graph matched the sum of component MIS values for all 432 triples B=3..8, N=1..36, k=1,2.

## Long-edge cleanup (written analytic bridge)

Fix 0<δ<1, discard the integers below δN, and take ε>0 so small that a=(1+ε)log 4<3/2. Call x regular if Ω(x;t)≤(1+ε)log log t for every t≥B. Here Ω(x;t) counts prime factors up to t with multiplicity. The unconditioned version of Sawin Lemma 4, using the same geometric grid in log log t and the same upper mean-value theorem, bounds the discarded irregular fraction by O_ε((log B)^(-η)) for some η>0. In detail, the moment without the roughness indicator is ≪ N(log t)^r for any fixed sufficiently small r>0, and Markov gives a negative exponent r−(1+ε')log(1+r) for a slightly smaller ε'>0. Sum from the first grid point above B; one can take r=ε'.

Orient every surviving long edge toward its endpoint x with larger Ω(x), breaking ties arbitrarily. Write x=du and the other endpoint as dv. Then Ω(v)≤Ω(u), v≤u/δ, and xu⁻¹=d implies
```
k x = u(u+v)t  for some t≥1.
```
In a shell H≤u<2H, u+v is comparable to H, and H≥δB/2. For regular x the bound on Ω(x;u+v) gives the same exponential majorant as Sawin's Lemma 5, now using all primes in the averaging factor and allowing all 2-adic valuations. Specifically each oriented primitive pair contributes at most a constant times
```
N · 2^(-Ω(u)-Ω(v)) · 4^(-Ω(u+v))
 · (log H)^a / H²
 · [(log H)^(-3/4) + (log(3N/H²))^(-3/4)].
```
The step when k=2 costs at most a fixed factor 4 from Ω(2); for k=1 no adjustment. Use 4^(-Ω(u))≤2^(-Ω(u)-Ω(v)). The unconditioned multiplicative average over t has the same exponent −3/4, with the product cut at min(u+v, N/(u(u+v))) up to fixed constants; use log(3N/H²) to stay away from zero (u²≤2N). Removing the roughness conditions in Sawin's Lemma 6 changes only the exceptional finite Euler factors: the unrestricted weights 1/2, 1/2, 1/4 at each prime give logarithmic exponent −7/4 by the same de la Bretèche–Tenenbaum theorem. Thus the shell count divided by N is
```
O_{δ,ε}((log H)^(a−5/2) + (log H)^(a−7/4)(log(3N/H²))^(−3/4)).
```
Summing dyadic H from ≫_δ B to √(2N) gives O_{δ,ε}((log B)^(a−3/2) + (log N)^(a−3/2)), as in Sawin Lemma 7 (split at log H=log N/4). In particular the limsup fraction of long edges on this regular interior tends to zero as B grows, for fixed δ. Delete one endpoint per long edge from a maximum set in the truncated graph, after the two initial deletions. No estimate on the size or shape of its optimizer is needed.

## Consequence and remaining work

For each fixed B, limsup f_k(N)/N ≤ C_{k,B}. The cleanup gives liminf f_k(N)/N ≥ C_{k,B}−δ−o_{B→∞;δ}(1). First let B grow, then δ decrease to zero. Thus the two ratios have genuine limits, with
```
lim_N f_k(N)/N = inf_{B≥3} C_{k,B} .
```
This identifies a common upper/lower target, but does not give a closed-form value or a useful numerical error bar yet. The estimates in the long-edge cleanup need independent referee checking, with explicit constants if using them to enclose the values numerically. The first standalone Lean milestone is the exact fixed-cut graph decomposition, including the converse inside each rough class. Do not treat this written proof, the small test, or the in-progress sub-0.73 replay as an audited exact density.
