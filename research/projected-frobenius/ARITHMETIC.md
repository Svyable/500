# Arithmetic Frobenius: exact residue-coset adapter

This extends the frozen projected-Frobenius determinant proof on the same
Mathlib revision. In a native finite group action on an algebra, the
arithmetic-Frobenius residue-congruence predicate describes precisely a
left coset of the prime ideal's inertia subgroup. Its cardinality is the
inertia order, not necessarily one. Frobenius also normalizes inertia.
The entire filtered finite average, not a representative on the full
representation space, therefore yields the exact restricted Euler factor.

The number-field specialization uses the literal ring-of-integers
arithmetic-Frobenius predicate and finite average appearing in the current
[Formal Conjectures draft #8059](https://github.com/google-deepmind/formal-conjectures/pull/8059)
(mzhorvath1, pin ccb5e7e465a268bf7393d0c6e1c508cb2cdbbebd).
The existing Mathlib finite-residue Galois theorem supplies a Frobenius at
each actual height-one prime; no extra local-existence axiom is imposed.

Conceptual donor: OpenAI, [family 387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#family-387),
Apache-2.0. Specifically the Artin specification and ComparatorBridge,
and the finite-level transport in BSD/LocalGlobal and BSD/FPlace/Action.
No donor proof copied. This implementation uses Mathlib's native
IsArithFrobAt and Ideal.inertia instead of a parallel arithmetic data model.

The chosen global prime over a base prime, comparison with the donor's
absolute-Galois localization, analytic continuation replay, and universe/
toolchain transport remain separate. No closure of FC #8059 or global Artin
holomorphy claimed; no mathematical priority claim.
