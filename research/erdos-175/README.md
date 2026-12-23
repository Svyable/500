# Erdős 175 • Odd prime squares and logarithmic multiplicity

[Problem and additional text](https://www.erdosproblems.com/175) ·
[Granville and Ramaré, Theorem 1* and §7](https://dms.umontreal.ca/~andrew/PDF/ramare.pdf)

The original squarefree question is solved. Granville and Ramaré also explicitly
identify 786 as the last exception for odd primes in the paragraph after Theorem 1*.
This is a verification of a known result. The logarithmic question is separate.

## The 19 intervals

For a prime power q = p^i, adding n to itself gives a carry at level i exactly
when 2(n mod q) ≥ q. If the carry holds at x then it persists until the next
multiple of q, excluded. Two levels for the same odd prime therefore certify a
whole interval by Kummer's theorem. For example 11² and 11³ work from 787 to
846 inclusive. At 847 the lower carry resets.

B33.bridge proves the odd square conclusion for 787 ≤ n < 2082. B33.boundary
rules it out at 786 using only primes below 40 and levels below 12. B33.last_of_GR
then gives the exact maximum **assuming** the published Theorem 1* in the form
n ≤ 5p² for a prime whose square divides the coefficient, for n ≥ 2082.
The theorem supplying this tail is not proved in these files.

The optional replay.py independently checks [787, 2^1617) in 24,595 intervals.
The verifier checks both endpoints by integer quotients and checks contiguity.
This is finite Python evidence, separate from the Lean declarations.

## The open logarithmic question

LogCut.reduction replaces the unspecified real constant by a positive integer K.
For every sufficiently large n one needs p^k dividing the central coefficient
with 2n ≤ 2^(Kk). Kummer bounds p^k by 2n, forcing p ≤ 2^K. LogCut.failure
expresses the exact negation as arbitrarily large simultaneous low-carry
witnesses for every K. The prime may vary with n. Neither direction is settled.

## Replay

Use a mathlib checkout at v4.35.0 (56a005855ea17e0b0958f73ec801ae140b0a1679)
with Lean v4.35.0. From that checkout set DIR to this directory's absolute path.

```sh
lake env lean -DwarningAsError=true "$DIR/B33.lean"
lake env lean -DwarningAsError=true "$DIR/LogCut.lean"
python3 "$DIR/replay.py"
```

Prepared with OpenAI Codex.
