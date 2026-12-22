# The quartic minimum on nine fully sensitive inputs

**Computer-assisted result.** For a Boolean function on nine bits of real multilinear degree at most four with f(∅) = 0 and f({i}) = 1 at every singleton, the minimum number of nonzero quartic coefficients is **27**. There are **four** minimizing functions up to coordinate permutation. The normalization fixes the sensitive input. The table counts labeled functions with this normalization.

| Lean table | Weight | Inputs with sensitivity one | Stabilizer order | Labeled functions |
| --- | ---: | ---: | ---: | ---: |
| table1 | 224 | 29 | 1 | 362880 |
| table2 | 224 | 30 | 1 | 362880 |
| table0 | 224 | 33 | 1 | 362880 |
| table3 | 288 | 72 | 1296 | 280 |

The last orbit contains the classical composition of three-bit not-all-equal with itself. The other three each have 26 quartics with coefficient −1 and one with coefficient +1. Thus the condition on the opposite neighbors in the [restricted theorem](Classify.lean) matters even for equality. The labeled count is 1088920. The four sensitivity statistics stay distinct even allowing input bit flips and output complementation.

**Verification boundary.** [FourProfiles.lean](FourProfiles.lean) gives the four explicit tables, polynomial certificates, support sizes, weights, sensitivity-one counts and an invariance lemma. [Anchor.lean](Anchor.lean) gives the averaging step below. [Twenty.lean](Twenty.lean) is the unconditional lower bound in Lean. The exclusion through 26 and completeness of the classification use the mathematical argument below and an external exhaustive computation. They have no Lean certificate here.

## 1. Find a coordinate with small cost

Write f' for f evaluated on the complementary set. Let z_i indicate f'({i}) = 0. The arrays a and b indicate zero pairs in f and f' respectively. Let t and r be the values on triples. Use A = ∑a and Z = ∑z, counting unordered pairs. Write x[S] for a sum over subsets of S and x_S for a sum over supersets of S, with the level of x fixed. For individual entries use parentheses.

Expand g = 8(1−2f) in Walsh characters, writing u, p, v, q for its coefficients on levels one through four. The [two-layer identities](README.md) give integer coefficients, f'(∅) = 0, A+Z ≤ 3, ∑v = 2Z and ∑q = 27+A−Z. Each q is minus the corresponding multilinear coefficient.

If N ≤ 27, the [slack identity](Equality.lean) bounds the sum of these costs by C = 9−2A−binom(A+Z,2).

* On levels one and two charge h(h+1)/2 for coefficient h.
* On level three charge h(h−1)/2.
* On level four charge (h−1)(h−2)/2 for h ≠ 0 and zero otherwise.

Split each cost equally among its coordinates. Multiply the shares by 12 to keep them integral. There are at least 9−2A−Z coordinates i with z_i = 0 and a_i = 0. For at least one such i the incident costs c_j by level satisfy

    L = 12c₁ + 6c₂ + 4c₃ + 3c₄ ≤ 12C/(9−2A−Z) < 14.

The denominator is positive for all the permitted A,Z. The last inequality follows by checking their ten possibilities. This is the key to avoiding a search over truth tables. Mark this coordinate and rename it 8, leaving the vertices 0 through 7.

## 2. The marked difference

Use the polynomial D(Y) = f(Y ∪ {8}) − f(Y) on the remaining eight coordinates. It takes values in {−1,0,1}. The mixed differences at the origin give

    M(jk) = t(8jk) + a(jk),      H(jkl) = q(8jkl),
    D(Y) = 1 − |Y| + M[Y] − H[Y].

Put U = u(8), V(jk) = v(8jk), h_j = z_j − b(8j). The following identities describe every possible marked difference.

    ∑H = 12+U,      ∑M = 18+U,       ∑V = −U,
    H_jk = 2M(jk) − V(jk),           V_j = 2h_j,
    p(8j) = 4−M_j−h_j,               U = b_8−Z.

For a derivation, taking differences in the two corners gives

    v(T)+q_T = 2(t(T)+a[T]),     −v(T)+q_T = 2(r(T)+b[T]−z[T]),
    p(ij)+v_ij+q_ij = 4(1+a(ij)),
    p(ij)−v_ij+q_ij = 4(1+b(ij)−z_i−z_j).

Indeed each character that contains the differing coordinates contributes a factor two per flip, and complementing reverses the sign on odd levels. Sum the pair differences to get ∑b = A+5Z and v_i = a_i−b_i+7z_i+Z. At a singleton, u(i)+v_i = 4z_i and p_i+q_i = 8−4z_i. Substituting into the sum of the pair equations through i gives q_i = 12+a_i+b_i−5z_i−Z. The marked formulas follow by substitution.

## 3. Exhaust all marked differences

[matrices.py](classification/matrices.py) lists the matrices M modulo relabeling. Entries lie in {0,1,2} and at most A are 2. Write k for their number. The complement of the simple support has 10−U+k edges. Generate all such simple graphs by deleting one vertex, taking a seven-vertex atlas representative, and adding back every possible neighborhood. The atlas check sums the sizes of distinct seven-vertex orbits to 2²¹. Mark every possible choice of k doubled edges. Colored incidence graphs identify isomorphic choices.

The following cuts are necessary.

* L ≤ 13 gives −2 ≤ U ≤ 1, and each p(8j) is in [−2,1]. At most two p entries lie outside {−1,0}, so every M degree is in [2,7] and at most two lie outside [3,6].
* If k ≥ 1, then U = 1 would cost 12 already and ∑V = −1 would cost at least four more. U = −2 would require Z ≥ 2, so A ≥ 1 forces the bound on L down to at most 9.
* For k = 3, A = 3 and Z = 0 give C = 0. Thus U = 0, V vanishes, h vanishes, M degrees are four or five, and no triple has all three M entries zero since it would require H < 0.

[star.cpp](classification/star.cpp) enumerates all completions of M to H. At most one entry of H can be negative. It would be −1 and cost nine in L. If M[S] = 0 on a triple, that triple must be the negative one. A negative entry requires M[S] ≤ 2. The algorithm includes both the all-nonnegative case and every possible negative location.

Enumerate h in {−1,0,1} with sum −U. Every positive h needs a marked opposite failure among the other vertices, so Z ≥ #{j : h_j = 1}. Also Z+U ≥ 0. Use the largest allowed local budget over compatible A,Z. Subtract the cost of U, the pair costs and any negative H. If B remains, then c₃ ≤ floor(B/4), hence ∑|V| ≤ ∑V² ≤ 2 floor(B/4)−U. The row sums force ∑|V| ≥ ∑|h|. Enumerate V with these constraints. Each V entry lies in [−2,3], at most one is 3, and V(jk) ≤ 2M(jk) except at pairs inside the negative triple where one more is allowed. The sum of absolute unfilled row demands cannot exceed twice the remaining absolute budget.

For each triple S require D(S) and D(complement S) in [−1,1]. Their sum is V[S]−h[S], by the marked formulas. This gives two intervals for H(S). Assign the lower endpoints, then meet the remaining pair demands H_jk by distributing integral units among incident triples up to their interval caps. At each selected pair, visit the possible triples in nondecreasing order to include every multiset of choices. A unit beyond multiplicity two pays the incremental cost in L. Finally evaluate D on all 256 subsets. [reduce.py](classification/reduce.py) identifies equivalent results with colored incidence graphs encoding zero and doubled M entries and all nonzero H entries by value.

## 4. Complete the opposite corner

[complete.py](classification/complete.py) fixes M,H and searches for the remaining a,b,z,t,r,q. The marked pair and triple values are recovered as

    b(8j) = z_j−h_j,     t(8jk) = M(jk)−a(jk),
    r(8jk) = M(jk)−V(jk)+h_j+h_k−a(jk)−b(jk).

Impose the previous sums, the pair differences, the triple sums and the fourth inequalities for every four-set S,

    2 ≤ t[S]+a[S]−q(S) ≤ 3,
    2 ≤ r[S]+b[S]−z[S]−q(S) ≤ 3.

Indeed the left expressions minus two give f(S) and f'(S). For the other quartics the range [−2,4] suffices. An entry below −2 exceeds the entire cost budget. A coefficient ≥ 5 requires A ≥ 3 by the first inequality, leaving no budget. Count only nonzero quartics. On an eight-set containing 8, the Walsh coefficient of g² vanishes. Only partitions into two disjoint four-sets contribute, so the sum of products of the two q values vanishes. These equations are linear after fixing H. Every genuine solution therefore survives the search. One expensive pattern is split further by A and Z, and for (0,1) by the position of the single opposite defect.

All cases must finish with INFEASIBLE or exhaustive OPTIMAL under all-solutions enumeration. [verify.py](classification/verify.py) forms the ordinary multilinear polynomial with successive coefficients 0, 1, −1−a, t+a[T], −q. It checks each returned function on all 512 inputs. Within each sensitivity profile the script explicitly transports coefficients by a permutation. It computes stabilizers by testing every permutation preserving the incident signed degree counts. Distinct profiles cannot be equivalent since coordinate relabeling preserves pointwise sensitivity.

## Reproduction and trust

Run `python -m pip install -r classification/requirements.txt` in a fresh Python 3.12 environment and then `bash classification/run.sh`. The run needs a C++17 compiler. The expected counts are 177276 marked matrices, 3839 completed links before quotienting, 1753 after quotienting, and 29 labeled completions before the final orbit comparison. The check depends on the enumeration code, graph canonization, and OR-Tools CP-SAT. The counts are from external computation. Neither a timeout nor a feasible partial enumeration counts as a proof of exhaustion.

The sensitivity ceiling and composed NAE construction are known. See [Tao's 37a catalogue](https://teorth.github.io/optimizationproblems/constants/37a.html), [Koshta](https://github.com/DennisKoshta/c37-degree-sensitivity-certificate) and [Wei](https://delphi.science/r/palomar/PALOMAR-2026-11-26-000003). The support minimum and classification concern the nine-bit endpoint. They leave the general exponent unchanged. No claim of priority or independent review is made.

## 5. Arbitrary ambient dimension

Suppose a degree-at-most-four Boolean function has nine sensitive coordinates at some input. Move that input to zero by flipping bits, complement the output if needed and put those nine coordinates first. These changes preserve the quartic support up to relabeling. Indeed a flip substitutes 1−x for x, and at degree four only the monomial itself contributes to its own transformed coefficient, with a sign. Restricting all extra variables to zero retains precisely the quartics on the nine marked coordinates. Thus the nine-bit search gives a lower bound of 27 in every dimension.

At equality, the restriction is one of the four listed tables up to permutation and no quartic uses any extra coordinate. Compare the table f with any parallel slice h. All terms containing only marked variables cancel. Each remaining term contains an extra variable and has total degree at most three, so h−f has degree at most two.

For each table we found an integer function w on the nine-cube satisfying

* w is strictly positive on zeros of f and strictly negative on ones.
* For every set S of size at most two, the sum of w over inputs containing S is zero.

Hence the scalar product of w with h−f is zero, but each summand is nonnegative and is strictly positive wherever the Boolean outputs differ. This proves h = f on every slice. In particular, all additional variables are irrelevant. Conversely any of the four tables with irrelevant variables appended attains 27. The four orbits remain distinct after removing irrelevant coordinates.

[First-principles Lean proof](Rigidity.lean). The integers were found by linear programming, rounding and correcting the moments in decreasing degree. The four packed tables use ten bits per input, with 512 added to each entry. Lean checks all signs and all 46 moments per table directly. The theorem FourBias.extraCosts proves the bound 28 for a degree-at-most-four extension of any listed table that changes on some parallel slice. It does not use the external enumeration. The assertion that every minimizing restriction is listed still depends on Sections 1–4.
