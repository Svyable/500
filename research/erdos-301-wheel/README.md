# Erdős 301: a finite wheel certificate and explicit affine bound

**Scope.** For a finite set A ⊆ {1,…,N} with no unit fraction equal to the sum
of other distinct unit fractions in A, we prove

    |A| ≤ (605258009 / 729303750) N + 9504.

The coefficient is approximately 0.8299121032. In particular, for
N ≥ 108126746, |A| ≤ 83N/100. This is an explicit strengthened bound on the
exact predicate in Formal Conjectures, not a solution of either limit
question. The result is AI-assisted research by Sven Hardy Benson.

**Prior art and limits.** Van Doorn's 25/28 bound is linked in the current
Formal Conjectures file. Wildberger's Dec 22 paper uses smooth divisor tiles,
with 17/20 formalized and 163/195 reported computationally:
https://hexagonmath.org/pdf/2612.05798v1 .
Cinna Davis has a substantially stronger *written* bound 179/240, not yet
formalized numerically according to the Dec 22 proof scope, and an
independently developed generic limsup characterization:
https://itsdavis.com/solved-conjectures/results/erdos-301-density/formalization/
and https://itsdavis.com/solved-conjectures/results/erdos-301-density/ordinary/proof/ .
We claim no numerical priority or historical resolution. We supply an
independent finite certificate and a uniform affine transfer checked in Lean.
Mathlib's LRAT proof generator is by Mario Carneiro; the proof certificates
are produced by CaDiCaL and checked by the Lean kernel.

## Mathematical spine

Take the 48 divisors C of 2520, sorted in increasing order. At the following
18 increasing cutoffs t, any unit-fraction-free subset of C omits at least
the number of cutoffs already reached:

    6,12,15,20,28,30,35,36,40,45,56,60,72,84,90,105,120,126.

The certificates use only exact reciprocal identities of 2–4 summands.
The Boolean variable for each denominator indicates omission. Each
forbidden identity must be hit; a unary counter encodes the budget, and
previous proved cuts enforce their lower bounds. Every candidate small
hitting set satisfies this CNF, proved in Lean. CaDiCaL is not trusted:
Mathlib's LRAT generator translates each proof into ordinary proof terms.
The exact CNF is matched to the Lean counter, and exact rational identities
are checked by kernel reduction. Each previous cut is discharged by a
named theorem, not an axiom or assumed solver result.

For B = {1,16,25,27,49,400,432,675,784,1225,1323}, the scaled boxes
    a*b*C,  gcd(a,210)=1, b∈B
are pairwise disjoint: all products b*c divide 210^7, and their 528
representations are distinct. For each t and b, every complete wheel
period up to N/(b*t) supplies 48 coprime core values. Thus the disjoint
omitted mass is at least
    Σ_{b∈B,t∈T} 48 floor(N/(210*b*t)).
The floor loss is at most 48·11·18 = 9504. This yields the stated affine
bound by exact rational arithmetic. The asymptotic statement follows
without a sieve or analytic donor theorem.

## Reproduction

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run `lake update`, `lake exe cache get`, then `bash check.sh`.
The committed generator produces all DIMACS/LRAT files from exact integer
identities using the Lean-bundled CaDiCaL. It is not part of the trust base.
`verify.py` independently checks every LRAT derivation, including with
Python's optimization flag. Generated certificate files are not needed
in version control; the committed Lean theorem module matches the exact
generated formulas before using them.

The endpoints are `Erdos301.bound`, `Erdos301.bound_83`,
and `Erdos301.upper_eighty_three_hundredths`. See `check.sh` for
warning-fatal builds, named axiom audits and independent kernel replay.
No upstream or Palomar submission is implied.
