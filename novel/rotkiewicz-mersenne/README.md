# Rotkiewicz · squarefree Mersenne numbers and non-Wieferich primes

**Status:** Lean proof of a classical theorem, unconditional, standard axioms only. No novelty
claim for the mathematics, and not the first Lean proof of this statement (see Prior work).

## Exact target

`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne` in Formal Conjectures
([FormalConjectures/Wikipedia/Mersenne.lean at 257e566](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/FormalConjectures/Wikipedia/Mersenne.lean#L243),
tagged `research solved`, left as `sorry` there):

```lean
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite
```

[Rotkiewicz.lean](Rotkiewicz.lean) copies the statement, its docstring, and the definitions
`IsWieferichPrimeBase` and `IsWieferichPrime` verbatim from Formal Conjectures at that commit;
`mersenne` is Mathlib's. It proves the implication; it does not prove either side, both of which
are open.

**Proof.** If only a finite set `S` of primes is non-Wieferich, lifting the exponent shows that an
odd Wieferich prime dividing `2^n - 1` divides it twice. So a squarefree `2^n - 1` divides the
product of `S`, which bounds `n`.

## The simple part U(n)

[MersenneSimplePart.lean](MersenneSimplePart.lean) is a separate, reusable layer (Sven's
suggestion). Let `U(n)` be the product of the primes dividing `2^n - 1` exactly once.

- `erdos936_mersenne_iff`: the Mersenne case of Erdős 936 (`2^n - 1` eventually not powerful) is
  equivalent to `U(n) > 1` eventually.
- `not_wieferich_of_dvd_U`: every prime dividing some `U(n)` is non-Wieferich.
- `dvd_U_pred`: every odd non-Wieferich prime `p` divides `U(p - 1)`.
- `U_unbounded_iff`: `U` is unbounded iff there are infinitely many non-Wieferich primes.
- `U_eq_of_squarefree`, `rotkiewicz_via_U`: at squarefree indices `U(n) = 2^n - 1`, which gives
  Rotkiewicz's theorem again.

These are elementary and likely folklore; they are recorded as a bridge for the Erdős 936 work,
not as a result.

## Prior work

- A. Rotkiewicz, *Sur les nombres de Mersenne dépourvus de diviseurs carrés et sur les nombres
  naturels n, tels que n² | 2ⁿ − 2*, Mat. Vesnik 2 (17) (1965), 78–80. The mathematics is his.
- An earlier Lean proof of the same Formal Conjectures statement, by GitHub user synsis, is linked
  in the open upstream PR
  [google-deepmind/formal-conjectures#9478](https://github.com/google-deepmind/formal-conjectures/pull/9478)
  (opened Dec 7, 2026). This proof was written independently on Dec 11, 2026, and is not a
  priority claim.
- A Palomar package of this proof on the Formal Conjectures pin (Lean v4.35.0-rc2) passed
  `lake comparator --paranoid` on six kernels; it is not yet public or registered.

## Check

Pins: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```
bash novel/rotkiewicz-mersenne/check.sh /path/to/pinned/mathlib
```

It refuses `sorry`, `native_decide` and new axioms, compiles both files with warnings as errors,
requires all seven axiom reports to be exactly `propext`, `Classical.choice`, `Quot.sound`, and
replays both modules with `leanchecker`. The workflow
[rotkiewicz-mersenne.yml](../../.github/workflows/rotkiewicz-mersenne.yml) runs it on every PR
that touches this folder.

No Palomar or Formal Conjectures submission is made here.
