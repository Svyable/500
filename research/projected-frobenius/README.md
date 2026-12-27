# Projected Frobenius determinant

Local finite-dimensional linear-algebra adapter, not a global Artin holomorphy proof.
The native Mathlib Reynolds projection onto subgroup invariants converts the
coset-average determinant on the full vector space to the restriction on the
invariant subspace. The determinant factorization uses the quotient action:
the quotient operator is identity. Invariance of the projection kernel is not
required. The reciprocal equality holds even when the determinant vanishes,
with Lean's totalized inverse.

Conceptual donor: OpenAI, [family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#family-387),
Apache-2.0, specifically
[the Artin spec](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Artin/Artin.lean)
and [native bridge](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Artin/ComparatorBridge.lean).
Original proof implementation here; no donor code imported or copied. The
global continuation proof, finite-prime correspondence to the FC definition,
and universe/toolchain transport are not claimed. No novelty claim for the
linear-algebra identity.

The finite subgroup is explicit; its representative must preserve inertia
invariants (the stated conjugation condition suffices). The included exact
two-dimensional controls distinguish omission of kernel invariance from
incorrect substitution of an arbitrary projection or a non-preserving map.
Actual local arithmetic Frobenius and inertia coset identification remain
separate hypotheses in a number-theoretic application.

Run the focused workflow for the exact pinned Mathlib build, named axiom
audit and independent kernel replay.
