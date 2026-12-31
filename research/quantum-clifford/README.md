# Direct Clifford QRACs: exact simultaneous biases at smaller memory

Status: research branch, certification gated by the exact CI head.

This package extends the **scope of the exact simultaneous-bias question** in
R. B. Rødgaard's December 15, 2026 manuscript
[A counterexample to the pointwise decoding conjecture for quantum random access codes](https://github.com/FSD-roedgaard/fsd-research/blob/0374dd45f23959222b0469d307cbab23ee851732/papers/pointwise-qrac/main.tex),
Theorem 3.1. The original theorem and C24 counterexample are
already formalized by Brett Kuprel's
[version-2 donor](https://github.com/Kuprel/oqm-c24/tree/d1830acbfd0310c01cd5891875596ade60c889b3),
Apache-2.0. We do not repeat those results, claim a new counterexample to
Lin–de Wolf, or claim historical novelty for Clifford encoding.

## Exact statement

For n >= 2, separate target biases b_i >= 0 with sum b_i^2 <= 1,
a single direct Clifford code on floor(n/2) qubits has exactly the
following attainable nonnegative simultaneous pointwise bias region:

* t_i = 0 on coordinates where b_i = 0;
* sum (t_i/b_i)^2 <= 1 (with the support condition independently imposed).

Every point in this region is obtained with equality at every input word
and coordinate. The converse quantifies over **every POVM with outcomes
the entire output word**, not just measurements with prescribed marginals.
The same region is precisely the universal guaranteed region at this
memory budget (and the donor's general sufficiency applies at any memory
budget). The memory size is a construction, **not a lower bound on
general QRAC implementations**. The b norm restriction differs from
Rødgaard's small individual-bias restriction: the direct case allows
coordinates greater than 1/2 and n=2,3,4, but does not cover b=(1/2,...,1/2)
for n>=5. The flagged donor handles that latter regime.

If Gamma_i are anticommuting traceless Hermitian involutions, d is their
matrix dimension and x_i is the input sign, use

    rho_x = (I + sum_i b_i x_i Gamma_i)/d.

The norm budget makes this positive semidefinite. Its trace is one,
and binary Clifford readout gives each b_i with equality. For any word
POVM Q, define its dimensionless moment

    c_i = (1/d) sum_y y_i Tr(Q_y Gamma_i).

The exact signed uniform-input average of actual bias at coordinate i is
b_i c_i, by orthogonality of distinct Boolean signs. The operator
inequality for a real Clifford combination gives sum c_i^2 <= 1.
For any nonnegative pointwise guarantee t, averaging and the norm bound
prove both necessary conditions. The donor's joint decoder gives
attainment; indeed every average bias vector (including negative entries)
of any word POVM can be made exactly pointwise on the direct code.

## One-qubit example and premise checks

Choose b=(3/5,4/5), a unit Bloch vector outside the donor's bias box.
All four encoded states are pure (trace one, idempotent). A common
retention factor 3/4 is impossible since 2(3/4)^2=9/8>1, while
retention 7/10 is attainable since 2(7/10)^2=49/50.
The exact pure-state and simultaneous-region conclusions are implemented
for n=2 or n=3 with a unit input Bloch-vector length.

Dropping the input norm constraint is genuinely invalid: b=(3/4,3/4)
gives determinant -1/32 for a proposed one-qubit state. Dropping the
zero-coordinate support condition is also invalid: with b=(0,1), the
two inputs differing only at bit 0 are identical states, so their
bit-0 biases are opposite under any common decoder, even though Lean's
total division would mechanically ignore a positive target at b_0=0.

The independent rational checker uses no floating-point arithmetic.

## Credits and scope

* Rødgaard's pointwise-decoding question, flagged construction and
  general sufficiency are mathematical inputs; Lin–de Wolf
  [arXiv:2506.01903](https://arxiv.org/abs/2506.01903) posed the conjecture.
* Brett Kuprel's C24 v2 provides the exact Lean matrix definitions,
  Clifford/PSD and trace operator lemmas, sign sums and joint decoding
  theorem. GitHub Actions fetches and builds the immutable Apache-2.0
  donor commit above; no copy of its source is vendored.
* Related mathematical predecessors include Gopal–Wehner,
  postmeasurement-information state discrimination (2010),
  Bluhm–Nechita [arXiv:1807.01508](https://arxiv.org/abs/1807.01508)
  on Euclidean joint measurability and spin systems, and
  Carmeli–Heinosaari–Toigo [arXiv:1911.04360](https://arxiv.org/abs/1911.04360)
  on QRACs and incompatible measurements. This package is a precise
  formal extension with actual consumers, not a claim to have invented
  Clifford QRACs or the compatibility ball.

Svyable research formalization, AI-assisted by OpenAI. No independent
human expert review or registry submission claimed.
