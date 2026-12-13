# Finite proofs for ten ProofAtlas ranks

All parent problems remain **OPEN** here. These are standalone core Lean 4.36.0 results. The implications below have explicit hypotheses. No claim of priority or change to the kill ledger is intended.

## Results

| Rank | Entry points | What Lean checks | Boundary of the result |
|---:|---|---|---|
| 399 | [Witness31](Witness31.lean), [Trifference](Trifference.lean), [NineInput](NineInput.lean) | A ternary length-ten code of size 31. [ThreeCuts](ThreeCuts.lean) proves unconditionally that any size-40 candidate shortens to ≥13 rows at length seven. Given `Exclusion9`, every 40-row code has heavy weights 3 or 4, and the size bounds in lengths 11 and 12 are 59 and 88. | The length-nine enumeration is external. The exact size at length ten is unresolved. |
| 476 | [Rota](Rota.lean) | In a 6 × 6 array, if a bad transversal becomes good on changing any one entry in either of two designated rows, those two rows suffice to repair all six columns. | Thinness is required for these two rows. The other four stay fixed. No assertion that every matroid has this property. |
| 476 | [RotaMarks](RotaMarks.lean) · [RotaUnits](RotaUnits.lean) · [proof](RotaMarks.md) | In dimension p+1, characteristic p odd, one off-diagonal equation guarantees a nonzero two- or three-mark score. A single mask works for every completion satisfying the trace and count identities. Rank six specializes to 32 tests with explicit counts. | The trace identities and their application to vector bases are written. This does not cover arbitrary matroids. |
| 320 | [Cyclic12](Cyclic12.lean) | No cyclic (157,13,1) difference set. Squaring modulo two doubles a shift, and 2²⁶ is −1 mod 157. This would make 13 points cover all 157 residues. | Cyclic difference-set presentation only. |
| 426 | [Tilings](Tilings.lean) | In a unique tiling of a positive cyclic period, replacing an odd-sized factor B by 2ᵗB preserves the exact representation count on every residue. | This tests a family of dilations. The mixed cyclotomic condition remains open. |
| 460 | [Heilbronn11](Heilbronn11.lean) | Goldberg's 11-point square configuration on a common denominator 18 has minimum area 1/27, 28 minimizers and 17 distinct areas. | Exact integer determinants. See also the separate [rigidity work on main](https://github.com/Svyable/500/tree/36a37add11b209775e726a268f15072ed148a3da/novel/460-heilbronn-11). |
| 431 | [Runner](Runner.lean) | For any nonempty list of positive integer speeds and gap 1/k with k ≥ 2, rational feasibility in [0,1] is equivalent to a time s/(i+j), where i and j are input speeds and 0 < s < i+j. | The same speed may occur twice. This bounds the time search for fixed speeds. It gives no speed bound. |
| 482 | [Folding](Folding.lean) | Canonical bounded continuant seeds propagate through squaring and the z-fold. All positive powers of 7 have bound 6. The denominators 11^(2^j) have bound 5. The ordinary odd fold at p ≥ 7 violates bound 5. | Encoded by products of digit matrices. No bound-five result for all powers of 7 or 11. |
| 258 | [Hadamard](Hadamard.lean) | For any four rows with all six distances 1338 in length 2676, the signed product sum is 4 modulo 8. | A necessary condition. No order-2676 construction. |
| 381 | [SquarePeg](SquarePeg.lean) | If the sides and diagonals satisfy 29 abs(dy) ≤ 70 abs(dx) + e, the bounding-box side is at most 239e. Equality is realized. Exact local chord control yields a uniform lower scale for grid approximants. | A fixed chart hypothesis. No supply of such charts for all Jordan curves. |
| 475 | [HotSpots](HotSpots.lean) | A positive binary mixture of boundary profiles with separating support forces strict inequalities on both sides for an entire family of projections. | The analytic construction of the mixtures for the first eigenspace and the domain limit are missing. |

## A length-seven search for trifference

[ThreeCuts](ThreeCuts.lean) gives an unconditional reduction for the size-40 case. A cut deletes one symbol class and erases that coordinate. Either two cuts retain at least 19 rows (any remaining coordinate then allows a third cut retaining at least 13), or the following holds for **every ordered pair** j,k.

- The one-cut tables satisfy the local balance laws. Hence every row contains three or four heavy symbols, and four rows have both j and k heavy.
- In those four rows the eight remaining coordinates have at most eight heavy entries altogether. At least four distinct coordinates i have at most one heavy entry each.
- Choose one such i. A light symbol repeats on the four rows. Cut that symbol at i, then the heavy symbol at j. Of the 18 surviving rows at least seven are heavy at k. One light symbol at k occurs at most five times. Cutting it retains at least 13.

The proof keeps the original row IDs and the separation property. In the second case a search may prescribe the first two coordinates of the pair and one of any five designated remaining coordinates, with the middle heavy deletion fixed. The length-seven extension search is outstanding. This reduction uses no shorter-length classification.

## The separate length-nine input

`Exclusion9` rules out exactly a length-nine 27-row code with a one-symbol shortening retaining at least 19 rows. Lean derives balance and the 27-row upper bound from this one input. For instance any 28 rows would contain two 27-row subcodes differing by one row. The two frequency tables cannot both be balanced at a coordinate separating those rows.

[Rectangle](Rectangle.lean) counts a Boolean incidence rectangle in both directions. [Shortening](Shortening.lean) proves preservation of the rainbow condition with row and column IDs retained. The size-40 first and second moments are 140 and 500. In length eleven the synchronized count X of marked symbols has a forced total of 60 for (X−3)(X−4), while each term is divisible by 56. This avoids a separate uniqueness argument for the fully marked word.

## Reproduction

From the repository root, run `bash novel/atlas-finite/check.sh` with elan and Python 3. The script builds all 17 modules in a clean temporary output directory, treats warnings as errors, rejects proof placeholders and native decision shortcuts, checks the reported axiom sets of 48 named declarations, and replays the compiled modules with `leanchecker`. It independently enumerates the reduced Latin squares of order six and evaluates all balanced matrix-unit patterns in orders four and six in Python. It also exports the named declarations with their dependencies to Lean4Lean. The permitted axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`.

These checks concern the statements as formalized. No Comparator run against a full Atlas conjecture is asserted.

## Sources and scope

- [Kurz, Trifferent codes with small lengths](https://arxiv.org/abs/2310.13563), Theorem 6 and the following computational remark. An unbalanced 27-row example with a 19-row shortening would also yield a 26-row example by dropping a row outside the shortening, or any row if all rows survived.
- [Agentic Information Theory, trifferent codes](https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html), December 2026 entries for the 31 base-three integers, pair table and synchronization observations. The Lean witness checker here is independent.
- [Goldberg coordinates as recorded by Tej Stead](https://math.tejstead.com/heilbronn/square/11/). The common-denominator certificate uses integers throughout.
- [Zaremba powers of seven](https://mathdiscoveries.org/results/zaremba-powers-of-7) for the folding background and scope of earlier work. The code here uses its own continuant representation.
