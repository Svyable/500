# Arithmetic amplification: same-object transfer dossier (2026-12-14)

Working abstraction inspired by the reported Alpöge/Claude and OpenAI arithmetic constructions, not an assertion that either external manuscript has been independently verified here. No external theorem dependency or ProofAtlas kill. Separate source verification remains necessary.

## Admission contract

Specify a single counterexample parameter x, a certificate C(x,m), admissibility, a nondegeneracy invariant, the local multiplicity gain, and a global bound on exactly the same certificate. Quantify all constants and the allowed range of m. A model with signal m x^(beta-1) and cost m^2/x motivates a square-root balance; it is not itself an analytic theorem. Repeating an identical witness is not independent amplification.

## First concrete deployment: Erdős #460

The same-endpoint, prime-labelled owner graph admits a product-divisibility certificate: across ALL positive rough rows at one endpoint, two different rows d<e share at most two distinct prime labels because three such primes have product >=e dividing a nonzero gap e-d<e. Counting collisions yields I^2 <= M(I+2N(N-1)), with I incidences, M distinct labels, N rows. For nonnegative weights w_d, let W=sum w_d, S2=sum w_d^2, Q=sum w_d^2|P_d|, I_w=sum w_d|P_d|. The global weighted consequence is I_w^2 <= M[Q+2(W^2-S2)], by expanding squared column loads and applying Cauchy–Schwarz. Exact-rational local replay checked 112,442 global row pairs at n=2..400. This is a finite written theorem, not full divergence. The linked draft source carries Lean candidates, sharp actual-endpoint fixture n=1156, and replay code:
https://github.com/Svyable/erdos-460/tree/research/460-prime-label-amplification-dec14

Do not conflate prime labels with owner identities. The actual #264 simultaneous cuts force large row neighborhoods, not growing label degree. A scale-sensitive weighted bridge is still needed.

## Atlas #399 trifference: overlap-aware certificate

Let C be N distinct ternary words of length L>=1; let A_i be the set of unordered triples of words taking all three symbols at coordinate i. For each triple T write h_T=|{i:T in A_i}|. Define H=sum_i |A_i|, J=sum_{i<j}|A_i ∩ A_j|. Trifference is exactly h_T>=1 for every triple, and

    H = sum_T h_T,
    J = sum_T binom(h_T,2),
    H >= binom(N,3) + 2J/L.

Proof: h_T(h_T-1) <= L(h_T-1) since 1<=h_T<=L. Sum. Equivalently L(H-binom(N,3))>=2J, an exact integer test. If there is a certified per-triple multiplicity upper bound M<=L, replace L by M. The bound is sharp at the level of this inequality (h_T in {1,L}).

For coordinate pair i,j, let B_ab count words with symbols a,b at i,j. Then

    |A_i ∩ A_j| = sum_{pi in S_3} B_0,pi(0) B_1,pi(1) B_2,pi(2).

This is the permanent of the 3x3 contingency matrix: a witnessing triple chooses one word in each row and each column. Thus a necessary certificate is

    L [sum_i n_i0 n_i1 n_i2 - binom(N,3)] >= 2 sum_{i<j} perm(B^ij).

This is a written elementary identity/necessary condition, not a new size bound, no novelty claim. Compare against existing #62/#98/#107/#120 moment/projection work before formalizing or claiming an improvement. Do not infer sufficiency from moments. For search at N=37,L=11, enforce the exact integer inequality and attempt stronger per-triple multiplicity caps on actual candidates; compare pruning against the existing signed moments. Reject any alleged gain obtained by repeating one coordinate.

## Next targets and gates

- Sidon: identify independent difference labels and common-object collision budgets, then falsify at matched moduli before deriving a uniform improvement.
- Rota: rank certificates over residue fields must survive actual ring lifts; do not inherit proof status across a bridge.
- #1103: control CRT certificate height and local prime multiplicities with the same cutoff.
- #936 and RH-dependent lanes: treat claimed new sources as dependencies only after exact statements, licensing, standard axioms, exact-head replay and transport are verified.

Every branch must label written vs computational vs Lean certified. No unconditional open-problem resolution is claimed by this dossier.
