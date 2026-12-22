# Four inequivalent fully sensitive quartics

On nine bits, composed not-all-equal gives a familiar degree-four function with sensitivity nine and 27 quartic terms. The other three examples have the same support size and full sensitivity at the same input, but weight 224 instead of 288.

The theorem `FourBias.fourProfiles` exhibits four Boolean functions. Each is zero at the origin, one on every singleton, has a real squarefree polynomial of degree at most four and has 27 nonzero fourth mixed differences at the origin. These differences are precisely the degree-four coefficients by inclusion-exclusion. The numbers of inputs where exactly one coordinate flip changes the output are 33, 29, 30 and 72, respectively. `FourBias.ones9_invariant` proves that the count is preserved by a bijection transporting the sensitive flips through a permutation of the coordinates. This distinguishes all four, even allowing coordinate flips and output complementation.

Each table is an integer with one bit per input. Two further integers encode its positive and negative monomials. Both modules carry complete proofs, including evaluation of the polynomial on all 512 inputs. The code relies on kernel reduction.

The [research project](https://github.com/Svyable/500/tree/df35cd246da2db8fc28ca99e9e7c15f1cc09db0b/research/four-bias) contains a separate computer-assisted enumeration. This snapshot makes no claim of exhaustiveness, minimality or priority. Codex developed the search, formalization and exposition under Sven Hardy Benson's direction.

Run `lake comparator` inside `quartic-profiles` with the pinned Lean version.
