# Breaking 0.89 in the explicit separated-suspension upper coefficient

This stacked packet leaves the prior certified 39/40 pin untouched. It proposes
the literal zero-inclusive bound h(n) ≤ sqrt(n) exp((1779/2000)sqrt(log n))
for n ≥ ceil(exp(25,000,000)).

* ProofCouncil's [Lemma A.5](https://arxiv.org/html/2607.09474v1#A1.SS3) gives
  the upper count of the antidiagonal-strip positive differences. Reverse
  reconstruct the horizontal, vertical, and every positive-triangle point
  to get the exact count 2W²+1+(W−1)(W−2)/2 for W≥2. A swap of ordered pairs
  proves the triangle count without division.
* The normalized positive coefficient starts at 5/2; recurse C'=C²+8^t
  while retaining the previous ordinary-difference bound. At t=16 the
  rational certificate C≤(999/1000)(163/40)^t holds, and the multiplicative
  deficit pays the additive term for all t≥16.
* The size coefficient is (99999/100000)^t at W≥100000. Choose scale
  x=(L+t/50000)/(4t−1) and ceiling loss exp(1/100000); use
  log(163/40)≤1.4051. Bracket 593t/250≤sqrt(L)<593t/125. The polynomial
  multiplier of the target scalar inequality reduces to ≤−0.005864 t²+
  2.82t≤0 for t≥1024.

The optimal asymptotic dyadic envelope of the *scalar majorant* with positive
coefficient base c and vanishing scale loss is 3sqrt(log c)/4, obtained at
u/t=2sqrt(log c), 4sqrt(log c). This follows by equalizing endpoint costs
of log(c)t/u + u/(8t). It is not a lower bound for h. The exact limiting
recurrence starting C=5/2, D=4 has numerical root ≈4.071596 and corresponding
envelope ≈0.88869; the actual construction may be better through overlaps.

Prior-art check: ProofCouncil Theorem A.1 states an unspecified constant,
with the displayed variable-depth bound then only in the paper. Current
Formal Conjectures commentary credits their power-exponent result. No
stronger explicit coefficient found in targeted search; no historical
priority claim. Nistal's lower side remains unchanged. No global optimality
or multiplicative-order closure claim.
