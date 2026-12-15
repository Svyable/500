# Doubled-support closure of the cyclic class — 13 Dec 2026

**Result (written proof + exact computational certificates, conditional on the inherited size-40 equality-case pair tables): no trifferent 40-word length-10 code has a heavy-support multiset invariant under a 10-cycle.** This is not a global upper bound of 39. It does not resolve the asymmetric case or the asymptotic rate, and it makes no priority claim.

## Reduction and proof

Use the heavy symbol 2 in every column, light symbols 0 and 1. Assume the inherited equality-case constraints from PR #4: 20 masks of weight 3, 20 of weight 4; 14 heavy words per column; 4 heavy-heavy per pair; and, in each pair table, 5 words for either specified light symbol in one column and heavy in the other, 4 for any specified pair of light symbols. Each column has 13 words of each light label.

The cyclic enumeration in PR #25, replayed here by check_doubled.py, has stage counts 191,64,40,12,4. The first stage enumerates cyclic orbit multisets of the given weights and pair moments, with multiplicity at most two (three identical supports cannot triffer). Every remaining stage is a necessary condition on a genuine code, not an assumption of sufficiency. The four surviving families each consist of two copies of each support in a set of 20 distinct supports. Each set is the union of one full orbit of weight 3 and one full orbit of weight 4, indexed by their minimum binary-mask representatives below. The labels of the actual ternary words have not been assumed cyclic.

### Lemma 1 — forced opposite labels

Write a doubled support as A, with two words A_0,A_1. If another support B has B minus A equal to the singleton {i}, the triple A_0,A_1,B_0 has only one possible rainbow coordinate, i: both A words are light there and B_0 is heavy. Therefore A_0(i) and A_1(i) must be opposite. This argument is independent of the labels of B_0.

### Lemma 2 — parity of equal pairs

At a fixed column i, put e_A=1 if the two words of support A have equal light labels at i, and 0 if opposite. Only supports not containing i are considered. If u_A is the number of light-1 words in the pair (0,1,2), then e_A+u_A=1 modulo 2.

There are 13 such supports, with 13 light-1 words by the column profile. Thus sum e_A=0 modulo 2. For each other column j, there are 5 supports heavy at j and light at i: (14-4)/2=5. Their light-1 count is 5 by the pair table. Thus sum e_A over that slice is also 0 modulo 2.

Lemma 1 fixes three of the 13 equal-copy indicators to zero in each column of every surviving family. Order the other ten by (support weight, mask integer). The ten parity equations (whole light slice, then j in increasing coordinate order, excluding i) form a homogeneous 10-by-10 system over F2. For column 0, the exact row masks are:

| Orbit representatives | Row masks |
|---|---|
| 11,101 | 1023,449,131,518,269,794,180,40,720,864 |
| 13,83 | 1023,417,674,5,523,406,332,152,592,864 |
| 19,43 | 1023,17,195,390,780,681,290,660,344,608 |
| 25,53 | 1023,137,298,676,273,707,390,788,600,96 |

Every matrix has trivial kernel, checked by testing all 1024 possible vectors. Cyclicity transports the support incidence and the forced zero constraints to each coordinate, so the corresponding matrix is invertible in every coordinate even for noncyclic ternary labels. The checker independently verifies all 40 matrices. Deleting any one equation leaves a kernel of size 2 (tightness control).

It follows that every doubled support consists of opposite light labels in every position where it is light.

### Lemma 3 — two-coordinate obstruction

Suppose three distinct doubled supports A,B,C have exactly two singleton-heavy coordinates i,j, with distinct heavy owners. Relabel the supports so A owns i, B owns j. At i, B and C are light; at j, A and C are light. Fix one copy of C. Choose a copy of B matching C at i (possible by complementary light labels). Independently choose a copy of A matching C at j. Then neither coordinate is rainbow. No other coordinate has exactly one heavy word, so no other coordinate can be rainbow. The selected three words are distinct because their supports differ. This contradicts trifference.

All four families contain such a triple, checked from their binary masks:

| Orbits | Support triple | Singleton coordinates (zero-based) |
|---|---|---|
| 11,101 | 11,22,281 | 2,8 |
| 13,83 | 13,26,83 | 2,6 |
| 19,43 | 19,38,533 | 5,9 |
| 25,53 | 25,50,106 | 0,6 |

This closes the full cyclic multiset subclass under the inherited constraints. The argument is also a reusable noncyclic reduction: any doubled support system whose parity equations with forced-opposite constraints have trivial kernel, and which admits a two-singleton/distinct-owner support triple, is unliftable.

## Reproduction and scope

- `python3 check_doubled.py` and `python3 -O check_doubled.py`: both executed locally with the independently reproduced cyclic enumeration functions, PASS 191 -> 64 -> 40 -> 12 -> 4 -> 0. Explicit guards verify the candidate set, all 40 kernels, all 400 row-removal controls, and the local copy-choice obstruction for all 16 label orientations per triple. Exact committed source replay on a checkout remains to be independently confirmed.
- `DoubledSupport.lean`: candidate Lean source formalizes the general slice parity identity, the abstract copy-choice obstruction, and four explicit column-0 finite kernel checks. No Lean executable was available; kernel exit status and axiom audit are not claimed. The full cyclic enumeration, the support-to-code bridge and rotations are written/computational rather than formalized.
- No reliance on SAT UNSAT status or floating-point rank. The finite checker uses integer masks and exact parity.
- Inherited pair-table hypotheses and small-code classification are not reproved in this extension.

## Next flip

Remove the cyclicity assumption. First attack all doubled support designs by searching for an incidence-kernel obstruction or a two-singleton witness that is independent of cyclicity; then cover mixed support multiplicities. The asymmetric support configurations are the remaining gap to a size-40 exclusion.
