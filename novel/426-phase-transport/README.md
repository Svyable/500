# Atlas 426 — sparse phase recovery and exact stride reconstruction

Two independent, donor-free bridges motivated by the all-phase descent of Prajapati ([arXiv:2609.22280](https://arxiv.org/abs/2609.22280)) and the splitting methods of Łaba–Londner ([IMRN 2025](https://doi.org/10.1093/imrn/rnaf090)). These are elementary structural lemmas, not a new proof of unrestricted T2 or an assertion of priority.

## Necessity-side compression

For a finite set I, contributions z_i in a commutative ring without zero divisors, and w_i != 1, a zero baseline sum and a zero sum with only coordinate i multiplied by w_i, for each i, imply (w_i-1)z_i=0, hence z_i=0. Conversely, individual zeros imply all weighted phase sums vanish. Thus n+1 tests suffice for this algebraic identification problem rather than the 2^n binary phase family. The two tests may be established using the donor's all-phase tiling theorem; they do not establish that theorem or replace its lower-period induction. To apply to roots of unity, the multiplier must genuinely differ from 1 (e.g. theta^R != 1), and the target contributions must match the actual dephased fibers. The ring lemma alone does not establish either premise. No claim of a new T2 proof.

## Sufficiency-side lift

For positive integer p and sets A,C in Z, put A_r = {q | p*q+r in A}. Literal unique representations A + pC = Z are equivalent to literal unique representations A_r + C = Z for every residue r in [0,p). The proof uses exact signed Euclidean quotient and remainder and preserves the common complement; no squarefree-period or finiteness premise. This gives both descent and reconstruction whenever a single strided complement exists. It does not assert that such a complement always exists (the arbitrary cyclic case is the hard part).

## Counterexample to an invalid bridge

Take A={0,1,3} and p=2. The even fiber is {0}, which tiles by Z, and the odd fiber is {0,1}, which tiles by 2Z. There is no single C that works for both: the singleton forces C=Z, but the pair then has two representations of 0. The exact failure of exchanging forall r exists C_r with exists C forall r is kernel-checked as `fiberwise_not_common`. This is not a counterexample to the CM conjecture or to the donor, which supplies common-complement data.

## Evidence

`PhaseTransport.lean` compiled locally against Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (clean tracked checkout), exit 0. All ten declarations report subsets of propext, Classical.choice, Quot.sound; no sorry. Source is independent of the donor's modules. CI rebuild at this branch head is a distinct gate, as is integrating these lemmas into the donor's exact root-order hypotheses. Earlier full endpoint replay is separately tracked in [PR #19](https://github.com/Svyable/500/pull/19); this branch deliberately does not reset its replay.

Run `bash novel/426-phase-transport/check.sh /path/to/pinned/mathlib` after obtaining the pinned Mathlib cache.

## Second attack: sparse tiling certificates and equal-size rigidity

The donor's PhaseIsolation.lean already proves single-coordinate Fourier zero isolation. Our earlier generalization is not a claim of priority for the n+1 method. The stronger extension here is at the actual convolution-certificate level. For arbitrary choices u_i(a), an additive observable L, and a fixed target T, the baseline and all single-coordinate substitutions imply all simultaneous choices. For finite additive groups, L is concretely realized as convolution by one fixed integral mask. With nonnegative contributions and complement, the exact convolution forces every phase sum to be Boolean: choose a positive complement coefficient and compare the corresponding term with the total 1. The positive coefficient is derived from the convolution equation, not assumed. Thus for n fibers and m possible choices per fiber, 1+n(m-1) exact certificates suffice rather than m^n, without assuming the simultaneous choices are tilings in advance. This does not claim a reduction of the donor's already-symbolic proof runtime; it gives a different sufficient certificate interface, and transport from the explicit function convolution into the donor's pinned AddMonoidAlgebra is not yet verified.

The equal-size kill test is A={0,1,2,5}, stride 2, fibers {0,1} and {0,2}. Both tile Z and both have size 2. For any nonzero signed gap d, a complement of {0,d} must satisfy C(t) iff not C(t-d), so its membership has period 2d. Such a complement cannot also tile {0,2d}. The equal-size example therefore defeats even the cardinality-matched independent-to-common complement inference. This is not a counterexample to the CM theorem.

Nine additional audited declarations: sparse_choices_iff_all, sparse_linear_tests_iff, pairCover_iff_flip, doubled_gap_obstruction, pair_two_tiles, equal_size_fibers_not_common, sparse_convolution_tests_iff, nonnegative_convolution_boolean, sparse_boolean_phase_family. The complete extended source passed local Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 with exit 0 and 19 audited declarations, no sorryAx or other nonstandard axioms. Exact-head CI is separate. The earlier source at 268a1d2 passed CI in run 49146628947. The independent T2 endpoint replay passed at e723145 (run 49146001984), tracked separately in PR #19.
