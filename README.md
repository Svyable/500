# Rigidity of four fully sensitive quartics

On nine bits, composed not-all-equal gives a familiar degree-four function with sensitivity nine and 27 quartic terms. The other three examples have the same support size and full sensitivity at the same input, but weight 224 instead of 288.

The theorem `FourBias.fourProfiles` exhibits four Boolean functions. Each is zero at the origin, one on every singleton, has a real squarefree polynomial of degree at most four and has 27 nonzero fourth mixed differences at the origin. These differences are precisely the degree-four coefficients by inclusion-exclusion. The numbers of inputs where exactly one coordinate flip changes the output are 33, 29, 30 and 72, respectively. `FourBias.ones9_invariant` proves that the count is preserved by a bijection transporting the sensitive flips through a permutation of the coordinates. This distinguishes all four, even allowing coordinate flips and output complementation.

Each table is an integer with one bit per input. Two further integers encode its positive and negative monomials. Both modules carry complete proofs, including evaluation of the polynomial on all 512 inputs. The code relies on kernel reduction.

**A genuine extension costs at least one quartic.** The theorem `FourBias.extraCosts` treats any degree-at-most-four Boolean function on nine marked variables and an arbitrary finite number of extra variables. Suppose setting the extra variables to zero yields one listed table. If some choice of the extra variables changes any output, there must be at least 28 quartic terms.

Indeed, with only 27 quartics every quartic already occurs on the marked variables. Subtracting two parallel slices then gives a quadratic polynomial. For each table f, Lean verifies a weight that is positive at zeros and negative at ones and whose sum against each monomial through degree two vanishes. The weighted difference between any other Boolean slice and f is pointwise nonnegative, so its vanishing sum forces equality everywhere. This is `FourBias.listed_rigid`.

The [research project](https://github.com/Svyable/500/tree/a249d2e83aed3dc325f5e4bc62269b5e782e7417/research/four-bias) contains a separate computer-assisted enumeration. This snapshot makes no claim of exhaustiveness, minimality or priority. Codex developed the search, formalization and exposition under Sven Hardy Benson's direction.

Run `lake comparator` inside `quartic-profiles` with the pinned Lean version.
