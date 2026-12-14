# Proof Atlas 399 — exponential rate

Run `bash check.sh` with elan installed. This downloads and verifies the
original external dependency, builds through TrifferentCodes.Functional
and audits the local results. No external source is vendored.

## Credit

[Filippo Girardi, Stefano Della Fiore, Ludovico Lami and Marco Dalai,
Trifferent codes have exponential growth strictly below 3/2, 12 December
2026](https://doi.org/10.5281/zenodo.25136973) established the breakthrough
and supplied the Lean dependency. Their Theorem 2 gives a saving of
10⁻¹⁰ for n ≥ 10¹². Their archive is distributed under CC BY-NC-ND 4.0.

## Joint bound

Rate.lean sharpens the logarithmic estimate by subdividing the argument
of the cubic majorant into 32 equal parts. A separate proof using the
unchanged two-point test and diagonal evaluations yields

    |C| (2/3)^n < exp(4 − 1.04616 × 10⁻¹⁰ n)    for n ≥ 10⁷.

Thus the prefactor-free bound in break_base has base
(3/2) exp(−1.046 × 10⁻¹⁰) for n ≥ 250000000000000.
The previous local calculation in BaseGap.lean is kept for comparison.
The strict sub-3/2 breakthrough belongs to the authors credited above.

Joint.lean combines this with the finite moment estimates from
../399-four-sqrt-two to prove n (|C|(2/3)^n)² < 31.99971 at every
length. Below 200 billion, use the linear saving for large densities,
the length bound for tiny densities and the quadratic estimate between
them. Above that length the exponential estimate alone suffices.

The script checks the archive SHA-256 and compiles the finite modules
against the donor toolchain in a temporary directory. No optimality or
external priority claim is made.
