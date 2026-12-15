# Portfolio pressure pass — 2026-12-13

Scope: research deductions, not a new PURE Lean claim. The immutable Palomar snapshot is unchanged. These four proof directions must receive independent Lean statement/axiom/replay audits before registration. No novelty or priority claim.

## 1. Trifference: leading envelope from length 73

Source: [FiniteBound.lean at a8e96a3](https://github.com/Svyable/500/blob/a8e96a3fc66923f655dbe0fd1c0a48ada308d3a2/FiniteBound.lean), theorem Contact399.finite_bound and defect_nonneg. Let mu=|C|(2/3)^n,
A_n=2n(28/29)^n+256(15/16)^n, B_n=2n(29/30)^n.
Then (n-16-A_n)mu^2+(32-B_n)mu <= 32. Both A_n and B_n decrease for n>=73: (n+1)r<=n for r<=29/30, and the third exponential is decreasing. At n=73, exact cross multiplication gives A_n<68/5 and B_n<123/10. Set u=sqrt(32/n). The quadratic is increasing on nonnegative inputs, and its value at u is greater than 32 if (32-B_n)sqrt(32n)>32(16+A_n). This follows at all n>=73 from (197/10)^2*32*73 > (32*148/5)^2, with positive sides. Thus mu<4sqrt(2)/sqrt(n). This reduces the length threshold of the existing strict leading bound from 768 to 73. At n=72 the original quadratic test fails; this is a limit of this test, not a counterexample code.

An exact root bound holds for n>=73: mu <= (sqrt((32-B_n)^2+128(n-16-A_n))-(32-B_n))/(2(n-16-A_n)). No claim of a new leading constant or exponential rate. The underlying half-power saving is Bhandari–Khetan, arXiv:2611.33212; credit the December 3 Agentic Information Theory note for the leading constant/second term, as in the existing package.

## 2. e(14,4): equality classification via dual slack

Source: [PR #44](https://github.com/Svyable/500/pull/44); certificate blob af44f048643fe97d58efddef2f781f82736e128b at novel/e14-4-kleitman/cert.json. For a shifted extremizer of size 15992, the existing upper bound permits at most 1079 of the 1471 small masks (size <=4) and there are 14913 large masks. Hence all large masks occur and exactly 1079 small masks occur. Denote small membership bits by x_m. Let c_m be the aggregate dual coefficient; write each valid row as L_r(x)<=b_r with positive integer weight w_r. The exact identity is

1079018-1000*1079 = sum_r w_r(b_r-L_r(x)) + sum_m (c_m-1000)x_m = 18.

All summands are nonnegative integers. Every row of weight >18 is therefore an equality. Use all shift inequalities x_m<=x_(m with one bit moved down) as well. For each row and unassigned variable, test its values 0,1 by the minimum and maximum possible lhs over the other unassigned bits. A value is impossible if the interval lies entirely above the rhs, or if an equality row has rhs outside the interval. Every forced assignment is a logical consequence of the already forced assignments. The exact replay of the 1404 certificate rows and 27209 shift inequalities fixes [731,1080,1225,1419,1471] variables after successive sweeps; every forced value is 1 iff popcount(m)+(m&1)>=4. Thus the only shifted extremizer is P_0={E: |E|+1[0 in E]>=4}. Run the original certificate checker before the new replay. Both this finite propagation and the original certificate need to be composed in Lean for PURE equality.

Reverse shifting gives the full classification up to permutation. If a single (i,j)-shift sends F to a star P_k (all sets of size >=4 and precisely the triples through k), and k is outside {i,j}, the star is invariant on every swap orbit, forcing F=P_k. If k=j (j>i), the star is not shifted in this pair, impossible. Otherwise k=i, and F contains all sets of size >=4, no smaller-than-3 sets, all triples containing both i and j, no triples avoiding both. For each 2-subset R of the remaining 12 points, exactly one of {i} union R and {j} union R occurs. If disjoint pairs R,S choose opposite centers, these two triples are disjoint and the remaining 8 points split into two 4-sets, a forbidden matching. Therefore orientations agree on disjoint pairs. The disjointness graph on 2-subsets of 12 points is connected (any two pairs admit a common disjoint pair), so all orientations coincide. F is P_i or P_j. Reverse a full finite compression sequence to conclude every unrestricted extremizer has this form.

Status: exact arithmetic propagation run against actual certificate; written inverse-compression argument. Equality theorem not Lean-certified here. Compare e(13,4) equality work already present; do not count it as a new result. Kleitman already determined e(sm-1,s) and e(sm,s), so e(15,4) and e(16,4) are not new numerical targets. Next genuinely interesting numerical gap: e(19,6) and other small-s values not covered by known theorems (priority audit required).

## 3. Online Rota: local rings and adaptive field extensions

Source: [PR #40](https://github.com/Svyable/500/pull/40), PrimeRota.Two.no_lookahead and ThreeMarks.ready.step/finish in Freeze.lean. If R is a commutative local ring with residue field k of odd prime characteristic p, every adaptive sequence of p+1 labelled R-bases of R^(p+1) admits an irrevocable row permutation strategy whose completed columns are R-bases. Reduce each basis modulo the maximal ideal, execute the existing field strategy over k, and use exactly those permutations over R. Final determinants reduce to nonzero elements of k, so are units of R. The argument includes mixed characteristic (e.g. Z_p). No efficiency claim.

Furthermore, the ready invariant is nonvanishing of a signed sum of products of determinants of locked cells. This scalar commutes with every injective field homomorphism (finite sums, products, determinant and zero/one are preserved). Thus the existing choice_second followed by ready.step remains a winning strategy when, before any later basis is revealed, the adversary may also enlarge the current field by an arbitrary field embedding. This is stronger than choosing the entire field in advance; the moves already made are preserved. No novelty claimed for the scalar-extension principle; Bollen–Draisma and Ercan arXiv:2612.11136 require precise comparison.

Falsifier to arbitrary commutative rings: take a product of n fields, n>=2, and the first basis equal to the identity in all components. In component t=0,...,n-1, let the second basis be the cyclic shift by t of the identity. For any proposed second-row permutation, choose a column j; one component t maps its second entry to the same standard basis vector as the first entry. These two vectors are dependent in that residue field, so that column can never be a basis of the product module. This rules out a naive local-to-global extension with a single common permutation.

## 4. Erdős #460: quantitative full-scan exchange obstruction

Source: [PR #257](https://github.com/Svyable/erdos-460/pull/257), UnboundedCompatibleLoss.md. Work with anchored greedy positive-offset weight W. Fix blocker b>=1 and an allowed additional displacement cost epsilon>0. For Y large choose an integer A>1 so log(1+2/A)<epsilon, and D=b!*ceil(Y^A/b!), large enough that all targets d=b+b!p for primes b<p<=Y satisfy d<=D. Put n=b+(D+1)*prod_(b<q<=D, q prime) q. Then n>b+D for large Y, and all prime factors of n-b exceed b. The original CRT argument shows b is selected and uniquely blocks every target among earlier selections; targets are mutually compatible and coprime to n.

For each additionally displaced selected offset r, choose a shared prime q of n-r and one of the targets n-d. It cannot be <=D: the only such prime of a target is p, already owned by b. The q chosen for distinct r are distinct by greedy coprimality. Also r>D and r>d, so q<=r-d<r. Consequently W(R)<=sum 1/q over these distinct primes. Their product divides prod_(d in F)(n-d), and hence sum log q <= |F| log n=O(YD), by Chebyshev's bound for log primorial. Split at Z=DY^2. The q>Z contribution is O(YD/(Z log Z))=o(1). By the prime reciprocal Mertens theorem, the contribution of D<q<=Z is at most log(log Z/log D)+o(1)=log(1+2/A)+o(1). Thus W(R)<epsilon for large Y while

W(F)= (1/b!)*log log Y+O_b(1).

Since log n is of order D by the upper and lower Chebyshev primorial bounds, log log log n = log log Y+log A+o(1). Hence along this explicit sequence the full greedy scan admits a packing with net gain

W(T)-W(G) >= (1/b!)*log log log n - O_(b,epsilon)(1),

and additional displaced weight <epsilon. All asymptotics here are written, not kernel-checked; formalizing the Mertens/Chebyshev bridge is the remaining obligation. This does NOT show the greedy sums on those same endpoints stay bounded, and does not solve Erdős 460. The deeper required theorem remains uniform on bounded-cost endpoints.

## 5. Contact-extension corollary (conditional on the written cost theorem)

Source: [Costs.md](https://github.com/Svyable/500/blob/fbc2a0283a5dde1a9ffffb1eade96b87932a8b89/novel/399-four-sqrt-two/Costs.md). For degree d>=5, length capacity n>=d and word budget M>=2d, the written simultaneous cost theorem implies exactly

E(d;n,M)=min(floor(d/3), 2(n-d), floor(2(M-2d)/3)).

Indeed each extension needs its own extra P word and at most two extensions share an extra coordinate/Q word, so the published minimum costs are equivalent to these three inequalities. Conversely choose t equal to the minimum, take the matching cost construction and pad with constant nonzero columns if necessary. This is a corollary of written, not yet formalized cost bounds; not an independent improvement of the global exponential bound. Main gate: formalize the double-block construction and at-most-two sharing, then use the envelope inside the global mask moment.

## 6. Portfolio status corrections and remaining gates

- #650: [PR #37](https://github.com/Svyable/erdos-650/pull/37) reports end-to-end f3(m)=m for all m<=13 at exact head 4f9fce3, workflow 49137713304. [PR #68](https://github.com/Svyable/erdos-650/pull/68) excludes all 14-label packets computationally but needs enumeration completeness and geometric adapter. Extract 13, not 9, after independent exact-head Comparator.
- #517: actual residual in #83/#84 is localization of joint defect under the finite-fiber factorization; mere zero-density support does not force comparable return windows. No new global transport proved.
- #514: #98 synchronizes a nontrivial radial filter across weighted paths; #99 extends last-visit/weighted length. Do not replace registered theorem until each stronger independent Challenge is certified.
- #1168: local hypothesis removal requires an exact combinatorial/ZFC bridge; do not register conditional components as unconditional.
- Atlas #426: #39 donor-dependent primary spectrum classification and #46 optimal-period candidate require exact dependency closure and provenance; #46 is not certified in its PR statement.
- Atlas #391: #49 reports the exact deletion min-max plus 229/12173 admissible deficit, but no prime shift counterexample; extract unconditional theorem separately, not the headline prime conjecture.

No merge or Palomar submission. The proof notes isolate mathematical claims, falsifiers and exact residuals for future Lean work.
