# Carrier pruning beyond bounded ratios (written analytic composition)

This is a continuation of the actual near-carrier finite averaging bridge; these broader estimates are written mathematics, not new kernel-certified endpoints. The finite bridge has explicit rough-count, prime-band, series, and proper-mean hypotheses. Exact sources: Svyable/erdos-460 #273, #352 at 7112c0c5f31ebe1ac15c436127f47d49aa944cb3, #353 at 41564d80b85530211adc906fb2ec118983031080, and #338. No change to those repositories or proof packages.

## 1. Subcritical logarithmic amplification, both conventions

For a selected positive offset b at endpoint n, let p range through its distinct prime divisors of n-b, with p>=c b for any fixed c>0. (The constants below may depend on c.) Set g(p)=(log(2p))^α for 0<=α<1, and let H(n) sum g(p)/p over these actual owner labels.

Claim: sup_N (1/N) sum_{1<=n<=N} H(n) < infinity, for both initial conventions. As a result any rejected-target carrier with distinct assigned labels per owner, total target reciprocal mass per label bounded by C g(p)/p, and owner/prime ratio bounded by a fixed constant, has a bounded-mean and cofinal-bounded carrier.

* Proper owners, first label. Sorting labels by size, g(p)/p is eventually decreasing; finitely many small p alter only the constant. The first label costs at most C_c (log(2b))^α/b. The existing #352 `late_proper_mean_le` applies for N>=4 to every admissible family (in particular actual greedy). Write y=log_2 D for D>=256, J=floor(log_2 y)-2. Then y/8<2^J<=y/4 and bandBase(J+1)=2^(2^(J+1))<=sqrt D. Its explicit bound
  (2+2*roughBandConstant*(J+2))*2^(-J)+bandBase(J+1)/(D+1)
  is O((1+loglog D)/log D). For N<4 the D-tail is empty. Partition logarithmic slabs exp(2^j)<=b<exp(2^(j+1)); the weighted proper mean on each slab is O((j+1)2^(-(1-α)j)), summable. Thus the first-label cost has bounded mean. The exact proper limit theorem is `FCReference.Erdos460.actualProperMean_wheel10_strict`; the tail theorem, rather than that bare limit, supplies the log moment.

* Proper owners, additional labels. Pair every label q after the first with the first label p<q. Upper-bound by unrestricted ordered prime pairs p<q dividing n-b, b<=p/c; q costs g(q)/q. For fixed b,p,q the positive-translate count through N is floor((N-b)/(pq))<=N/(pq), with no extra end-point error. Reverse the b-sum: there are at most p/c such b. Consequently the mean additional tariff is <=c^(-1) sum_{q prime} π(q)g(q)/q² < infinity. Chebyshev gives π(q)<<q/log q and the prime reciprocal log power sum converges for α<1.

* Rough owners. Every label p>b and n-b=pt, where all factors of t exceed b. The unit case t=1 contributes at most c^(-1) N^(-1) sum_{p<=N}g(p)=O((log N)^(α-1)), bounded. For t>=2, T=(N-b)/p must exceed b. Uniform upper sieve (as in #273, choose sieve cutoff b^η with fixed small η) gives Phi(T,b)<=C T/log(2b) for T>=b, with the unit case already removed. Therefore the mean rough tariff is bounded by
  C sum_b [1/log(2b)] sum_{p>=c b} g(p)/p²
  << sum_b 1/[b(log(2b))^(2-α)] < infinity,
  using the prime-square tail bound by Chebyshev/partial summation. All finitely many small b are harmless.

Thus one-hit labels cannot supply a divergent carrier, even with unbounded p/b. At α=1 the unrestricted pair and rough majorants above become log-log divergent; this is a summability boundary of this argument, NOT an actual lower bound at the critical exponent.

## 2. Genuine preliminary survivors prune even the formal log/p amplification

Fix small δ>0, and consider a preliminary surviving offset d in a dyadic shell X<=d<2X, 2X<=n: n-d has no prime factor <=X^δ. An actual earlier owner b<d with shared prime p necessarily satisfies p>X^δ and d=b+kp with integer k>=1. Then n-d=p(t-k), t=(n-b)/p. For k in a dyadic interval K<=k<2K, X>d/2>=pK/2>=K; every genuine surviving quotient t-k therefore avoids primes <=K^δ. The interval has length K and arbitrary start; the standard uniform upper sieve of #273 with cutoff a smaller fixed power of K gives O_δ(K/log(2K)) such k (K=1 direct). Weighted mass is O_δ(1/[p log(2K)]) per dyadic band. Since d<2 p^(1/δ), there are O_δ(log(2p)) such bands. Their sum is O_δ((1+loglog(3p))/p).

This is an α-subcritical weight for any fixed α>0. By section 1, for any fixed C, the total preliminary-survivor rejected mass charged to actual owners b<=Cp has bounded mean; assign one actual blocker per rejected target or overcount all. The anchor b=0 is handled separately: p|n and its same quotient-sieve budget has mean bounded by sum_p(1+loglog(3p))/p². Thus anchor plus bounded-owner-ratio obstruction mass admits arbitrarily late bounded-carrier points. No assertion is made on every hypothetical bounded-full subsequence.

Assuming the usual uniform lower fundamental lemma for the preliminary sieve (for example level X^(1/2) and δ<1/10, s>2), the number of preliminary survivors in each sufficiently large dyadic shell is >=c_δ X/log X uniformly in the endpoint: all residue counts have remainder O(1). The reciprocal sum over all such shells 2X<=n is >=c' loglog n-O(1). At cofinally chosen endpoints where the bounded-ratio obstruction mass is bounded, either actual full mass or the late-owner rejected mass b>Cp must account for this supply. Choosing an increasing C_j and then a sufficiently late bounded-carrier endpoint n_j at each stage gives F(n_j)+LateRejected_{b>C_j p}(n_j)→infinity. This is a same-endpoint alternative on chosen points only; it does not prove either summand diverges, and does not constrain every hypothetical bounded-full subsequence.

## 3. The actual late owner quotient wall

For actual acquisition of p at selected positive offset b, write s=(n-b)/p and K=floor((b-1)/p). Each earlier positive p-hit a=b-jp (1<=j<=K) is rejected by some previously selected owner c<a (or anchor), with shared prime q distinct from p. Indeed p is unspent until b; q divides n-a=p(s+j), so q divides s+j. The prime q's chronological deadline is j<=floor((b-c-1)/p). The terminal s is coprime to the prime product of all earlier actual owners. Thus s+1,...,s+K are a covered Jacobsthal run with chronological deadlines. The later potential hits correspond to positive s-j; preliminary survival restricts their sieve factors.

This is not a new height-only charging proof. Actual q labels can be reused across many earlier slots and p-lanes. Terminal quotient s=1 permits arbitrarily late acquisition but no subsequent positive p-hit. For anchored n=P(y), every p with n/(y+1)<p<n and p not dividing n acquires only at translate p: all other valid multiples kp have 2<=k<=y and share an anchor factor. Here b/p can grow with y, but s=1 and the later-target carrier is empty. The harmonic label tariff on p>=n/(y+1) itself goes to zero by PNT (indeed even with loglog amplification). Backward delay alone cannot force critical forward supply. The residual is joint common-endpoint arithmetic for the two-sided quotient run with s and surviving forward multipliers both large, retaining distinct actual owner labels and not charging the same earlier owner across lanes without a valid amortization.

No pointwise resolution or novelty claim. No Palomar or upstream action.

## 4. Actual two-sided counterexample to height-free late-owner amortization

**Written parametric theorem, anchored convention only.** Fix any 0<δ<1/4 and any integer delay multiplier K>=2. Choose a prime p arbitrarily large, p>primorial(K+1), p≫K². Let Q be primorial(K+1); choose r∈[1,Q] with r≡−p(K+1) mod Q, so 0<r<p. Put b=r+Kp and D=ceil((b+p(p+1))^δ). For large p, D<sqrt p<p. By Dirichlet choose prime s>b+p²+1 with s≡1 modulo primorial(max(K+1,D)). Set n=p(s+K)+r=b+ps.

Then n divisible by every anchor prime through K+1. Earlier p-hits r+jp (0<=j<K) are rejected by the anchor: quotient s+K-j is divisible by a prime divisor of 1+K-j. At b the translate ps is coprime to the anchor and earlier owners: p has not yet been spent and s>b cannot divide an earlier translate that differs by less than s. Thus b is actual selected, proper and b/p>=K. This uses the actual anchored source greedy acceptance gate; no unanchored claim.

For every prime q∈[sqrt p,p], let k=q+1 and d=b+kp. The quotient s-k≡−q mod every prime at most D, hence n-d=p(s-k) has no prime factor <=D, since p,q>D. The target is below n; d<=b+p(p+1), so D>=d^δ and in particular this is a genuine preliminary survivor at its dyadic scale. It is rejected by the actual earlier owner b sharing p. The targets are distinct, and q>=K+2 for large p; d<=2pq and b>=Kp. Thus the ratio of their reciprocal mass to the cost 1/b is at least (K/2) sum_{sqrt p<=q<=p, q prime}1/q, tending to (K/2)log 2 as p→infinity. This grows without bound as K grows, even for a late owner with a large nonunit terminal quotient and many actual future preliminary survivors.

This rules out a height-free per-owner amortization (not the existence of a globally compensated pricing rule, and not divergence itself). The height dependence is explicit: s-1 divisible by primorial(D) and n>=ps, so log n≫D≈p^(2δ). No assertion of a polynomial-height realization is made. The finite source-facing theorem states the divisibility and actual anchored greedy hypotheses exactly; Dirichlet and Mertens supply the written unbounded family. Ten exact finite packets (K from 2 to 16) independently replay 49,376 forward targets, including actual direct greedy-prefix replay for the two smallest. Comparator/priority/Palomar not claimed.

## 5. Stronger owner-ratio pruning: every strict sublogarithmic power

Fix α,β>=0 with α+β<1. Permit labels p as small as b/(log(2b))^β and weight g(p)/p, g(p)=(log(2p))^α. For large b, that restriction implies b<=Cβ p(log(2p))^β: indeed log p>=log b−β loglog(2b)>=(1/2)log b for large b. The finitely many small values can be absorbed by increasing Cβ.

At a proper owner, the first label's price is <=C(log(2b))^(α+β)/b, with finite mean by the uniform finite-N proper-tail estimate in Section 1 (strict α+β<1 is essential). For additional labels the same reverse counting of prime pairs now allows at most Cβ p(log(2p))^β choices of b. Therefore the mean extra tariff is <=C sum_{q prime} g(q)(log(2q))^β π(q)/q², finite for α+β<1. Rough owners still have p>b, so the rough bound in Section 1 is unchanged. For actual preliminary survivors the multiplier tariff is Oδ((1+loglog(3p))/p), subcritical for every α>0. Choosing α<1−β proves bounded mean for every fixed β<1, not at β=1. The anchor term is unchanged.

Hence the cofinal joint alternative in Section 2 may use growing thresholds b/p>(log(2b))^(β_j), with β_j↑1 and the endpoint chosen sufficiently late at each stage to absorb its own mean-bound constant. This is cofinal only, not a uniform bound on arbitrary full-bounded endpoints. It does not prove sharpness of the critical boundary, or actual divergent late supply.
