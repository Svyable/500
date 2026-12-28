# Odd-order free actions compress pair verification

Inspired by the cyclic construction in Nelson's [near-resolvable designs of odd prime-power order](https://hexagonmath.org/pdf/2612.10074v1), especially the pair orbit reduction. The public [MIT Lean donor](https://github.com/cbnnexus/near-resolvable-designs-odd-prime-powers-lean/tree/b2a658393be9253e257469479a93e87dc72ab48d) is separate; no donor code copied. This package proves a generic native Mathlib lemma, not a new construction or priority claim.

If a finite group of odd order acts freely on a finite set of points, its action on distinct unordered pairs is free: a nonidentity pair stabilizer would swap the points, so its square fixes either point and is identity. Odd order rules out that involution. Thus the number of pair orbits times the group order equals the binomial pair count. Any invariant pair property is equivalent to checking one representative per orbit.

For the parameter sets 82 points with group order 41 and 290 points with group order 145, there are exactly 81 and 289 pair orbits, respectively. This does not certify that any particular block family is equivariant or has the desired coverage; those are a separate client obligation. The smallest even-order falsifier is the swap of two points, which fixes their unordered pair.

Independent exact cyclic-translation test on two copies of Z/mZ for q=3,5,7,9,11,13,17 and m=(q²+1)/2: every pair orbit has m elements; representative counts 9,25,49,81,121,169,289. Source checks use only Mathlib's Finset action and orbit-stabilizer quotient. Candidate pending exact-head gate.


## Native block-family consumer

`BlockOrbitChecker.lean` imports the existing orbit reduction and proves:

- `blockCount_smul`: every permutation of block indices implementing the point action preserves containment multiplicity, even with repeated blocks and without any oddness or freeness restriction.
- `pair_count_iff_representatives`: the desired pair multiplicity holds globally iff it holds at quotient representatives.
- `pair_count_iff_covering_set`: an explicit finite representative set with an orbit-coverage certificate suffices; no noncomputable quotient choice is needed.
- `developed_count`: the exact count in a group-developed family is the sum of the seed-specific translated containment counts.
- `developed_pair_count_iff`: developed families have automatic block equivariance by left translations; the finite seed sum only needs to be checked at representative pairs.
- `Regression.three_cycle_pair_count`: one two-point seed developed over the cyclic group of order 3 has pair multiplicity one.

The count is on indexed blocks, not a deduplicated set; repeated seeds retain their multiplicity. In odd free actions the earlier theorem gives the exact orbit count. In the independently evaluated finite instances of Nelson's construction, the q=9 case has 82 points, 738 indexed blocks, 3,321 pairs, and pair multiplicity 8 (81 representative pairs); q=17 has 290 points, 4,930 indexed blocks, 41,905 pairs, and multiplicity 16 (289 representatives). These two computations are external numerical verification, not kernel certificates of Nelson's block families. This native module supplies the generic consumer; a concrete orbit-coverage certificate and a checked list of seed blocks are still required to certify those designs.

The mathematical inspiration remains Christopher Nelson's near-resolvable cyclic construction; no donor Lean code copied, no construction or novelty claim.
