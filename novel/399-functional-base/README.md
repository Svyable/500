# Proof Atlas 399 — exponential rate

Run `bash check.sh` with elan installed. This downloads and verifies the
original external dependency, builds through TrifferentCodes.Functional
and audits the three local results. No external source is vendored.

## Credit

[Filippo Girardi, Stefano Della Fiore, Ludovico Lami and Marco Dalai,
Trifferent codes have exponential growth strictly below 3/2, 12 December
2026](https://doi.org/10.5281/zenodo.25136973) established the breakthrough
and supplied the Lean dependency. Their Theorem 2 gives a saving of
10⁻¹⁰ for n ≥ 10¹². Their archive is distributed under CC BY-NC-ND 4.0.
We use their unchanged functional estimates, including their test polynomial,
random restrictions, parity cancellation and Fourier bounds.

## Local contribution

For every unrestricted trifferent code of length n ≥ 10⁷ we prove

    |C| (2/3)^n < exp(4 − 1.0397 × 10⁻¹⁰ n).

Keep the full slow diagonal decay 0.0010397 R, for R twice the floor
of n/10⁷. Set d = 1.0397 × 10⁻¹⁰ n − 4. If density is at least exp(−d),
the constant coefficient gives a test value at least exp(−2d)/8.
Each of the three exponential errors, including the inverse density factor,
is at most exp(−2d)/128 before the respective multipliers 2, 2 and 8.
The contradiction uses 12/128 < 1/8.

The finite inequality implies a limsup base at most (3/2) exp(−1.0397 × 10⁻¹⁰)
by taking nth roots. The Lean endpoint break_base also gives the pure power
with exponent saving 1.0396 × 10⁻¹⁰ for n ≥ 4 × 10¹⁴.
Use the original theorem at earlier lengths where it is stronger.
No claim of optimality or priority for numerical optimization.
