# Odd-order free actions compress pair verification

Inspired by the cyclic construction in Nelson's [near-resolvable designs of odd prime-power order](https://hexagonmath.org/pdf/2612.10074v1), especially the pair orbit reduction. The public [MIT Lean donor](https://github.com/cbnnexus/near-resolvable-designs-odd-prime-powers-lean/tree/b2a658393be9253e257469479a93e87dc72ab48d) is separate; no donor code copied. This package proves a generic native Mathlib lemma, not a new construction or priority claim.

If a finite group of odd order acts freely on a finite set of points, its action on distinct unordered pairs is free: a nonidentity pair stabilizer would swap the points, so its square fixes either point and is identity. Odd order rules out that involution. Thus the number of pair orbits times the group order equals the binomial pair count. Any invariant pair property is equivalent to checking one representative per orbit.

For the parameter sets 82 points with group order 41 and 290 points with group order 145, there are exactly 81 and 289 pair orbits, respectively. This does not certify that any particular block family is equivariant or has the desired coverage; those are a separate client obligation. The smallest even-order falsifier is the swap of two points, which fixes their unordered pair.

Independent exact cyclic-translation test on two copies of Z/mZ for q=3,5,7,9,11,13,17 and m=(q²+1)/2: every pair orbit has m elements; representative counts 9,25,49,81,121,169,289. Source checks use only Mathlib's Finset action and orbit-stabilizer quotient. Candidate pending exact-head gate.
