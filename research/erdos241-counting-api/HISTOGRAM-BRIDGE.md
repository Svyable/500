# Erdős 241 — direct histogram transfer of the continuous energy bound

Written proof and candidate Lean analytic/arithmetic cores. No claim to solve White's variational problem, the full asymptotic, or to be first to derive an asymptotic corollary from existing results. Independent of the active B3 multiplicity bridge. Source of the stronger continuous lower bound: Andrew Rechnitzer, [arXiv:2602.07292v1](https://arxiv.org/abs/2602.07292), February 7 2026, Theorem 1, rigorous numerical enclosure of ν₂². We only use the safe truncated lower bound c=0.574639607151, NOT rounded up. Its 128-digit certificate remains outside Lean.

## Finite theorem (written)

Let A⊆[1,N] be a B3 set, k=|A|≥1, integer u≥1, I=[0,u−1], L=N+u−1. Let c>0 be ANY universal lower bound on continuous unit-mass autoconvolution squared L2 norm on [-1/2,1/2]. Then

    k³ ≤ 2L (1+k(1+√(8u))/u)/(c+1/(4L²−1)).

In particular replacing its denominator by c gives the simpler bound. Choosing u=ceil(N^(8/9)) and using k³≤18N gives k³≤(2/c)N(1+O(N^(-1/9))). The coefficient (2/c)^(1/3)≈1.51546116979 with Rechnitzer's bound, as a transfer of his antecedent, not a new asymptotic-priority claim.

## Book proof

H=1_A*1_I, supported on [1,L], has mass M=ku. Let b=H*H be the discrete autoconvolution with 2L−1 knots, zero outside. Form the unit-mass histogram f on L equal cells of [-1/2,1/2], heights L H_j/M. Its continuous autoconvolution is affine between equally spaced knots with values L b_s/M². This follows by summing triangular hats, because the convolution of two width-w indicators starting at a,b is max(0,w−|t−(a+b+w)|).

Write E=Σ b_s² and D=Σ (b_s−b_(s−1))² including the zero endpoint knots. Integrating a squared affine segment gives (a²+ab+b²)/3 times its width. Hence exactly

    ∫(f*f)² = L/M⁴ (E−D/6).

A finite endpoint Cauchy inequality adds a correction. Set ℓ=2L−1, extend b_(-1)=b_ℓ=0, and d_j=b_j−b_(j−1) for 0≤j≤ℓ. Since Σd=0, telescoping gives Σ b_j=Σ(ℓ/2−j)d_j=M². As Σ(ℓ/2−j)²=ℓ(ℓ+1)(ℓ+2)/12, Cauchy yields D≥12 M⁴/[ℓ(ℓ+1)(ℓ+2)]. The equality shape is the discrete parabola. Thus cM⁴ ≤ L(E−D/6) gives

    (c+1/(4L²−1))M⁴ ≤ L E.

For the upper jaw define q_A(h) as ordered count a+b−c−d=h and d_A(h) as ordered count a−b=h. Exact ordered-tuple expansion gives E=Σ_h q_A(h)q_I(h). q_I is even, q_I≤u³ by fixing three entries, support |h|≤2(u−1), Σ q_I=u⁴. Use the existing `GreenB3.green_lemma16`: q_A(h)≤2k(1+d_A(h)). For every a there are at most 1+√(8u) elements b with |a−b|≤2u, because the local Sidon set spans at most 4u and has distinct positive differences. Consequently E≤2ku⁴ + 2k²(1+√(8u))u³. Cancel k u⁴ and obtain the result.

## Verification boundary

The source candidate formalizes the exact two-box overlap, a squared affine segment, finite endpoint sum correction and scalar cancellation. The finite sum of hats into the full histogram, eight-tuple regrouping plus local Sidon estimate, derivative Cauchy and asymptotic specialization remain written-only. The c lower bound from Rechnitzer must be certified separately. No closed White theorem until all bridges are checked. The exact arithmetic checker independently computes all finite energy identities/inequalities on small B3 sets.
