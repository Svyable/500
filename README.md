# How many quartic terms does full sensitivity require?

Consider a Boolean function on nine bits of **real multilinear degree at most four**. Normalize it to be zero on the empty input and one on every singleton. A quartic term means a size-four squarefree monomial with a nonzero real coefficient. Write N for the number of such terms. For a four-set S let q(S) be the **negative** of its coefficient, equivalently minus the alternating fourth difference at the origin.

* **Unconditional.** N is at least 20. Composing three-input not-all-equal with itself has exactly 27 terms. Thus the minimum lies in [20, 27].
* **Exact restricted result.** Suppose all nine neighbors of the opposite corner have value one, and q(S) ≤ 1 for every S. The latter condition allows negative q. Then N ≥ 27, with equality precisely when the Hamming weight is 288 and every q(S) belongs to {0, 1}. The same example attains equality.
* **Four distinct examples.** Counts of inputs of sensitivity one are 29, 30, 33 and 72. These distinguish all four even allowing input and output complementation. Three examples have weight 224 and one has weight 288.
* **External computation.** The [separate enumeration](https://github.com/Svyable/500/blob/df35cd246da2db8fc28ca99e9e7c15f1cc09db0b/research/four-bias/Classification.md) gives a minimum of 27 with four orbits. This Lean package proves the averaging step and certifies the four examples. Exhaustion remains outside the kernel.

## Why 18 fails

Write 8(1 − 2f) in Walsh characters with integer coefficients w. For a four-set S we have w(S) = q(S). Let A count unordered pairs giving zero, Z count zeros at distance one from the opposite corner, and z = w(∅). The two-layer identities give z = A + Z − 1, weight 32(8 − z), and ∑ q = 27 + A − Z. The opposite corner is zero. The energy argument gives

    N ≥ 18 + 2A + binom(A + Z, 2).

If N ≤ 18, then A = 0, Z ≤ 1 and all the integer inequalities in the energy argument are equalities. In particular the first two levels take values in {−1, 0}, the third in {0, 1} and the fourth in {0, 1, 2}. The signed sum on level three is 2Z and on level one is −2Z. The difference of the Walsh expansion at complementary arguments is therefore at most 8Z in absolute value. A zero at an antipodal neighbor would give a difference of 16 against the corresponding singleton. Hence Z = 0, and the odd levels vanish.

There are now exactly nine four-sets with coefficient q = 1, since the 18 positive coefficients sum to 27. Call their family H. For any pair or triple T the sum of all Walsh coefficients on supersets of T is even, by taking a mixed difference and using divisibility by 16. In particular each triple belongs to an even number of members of H.

Every coordinate i occurs in H. Otherwise every pair coefficient through i vanishes by the same parity rule. Only quartics could then contain i. Their sum is 8 by sensitivity. Sum the differences of 8(1 − 2f) between each singleton and its i-flip. Every summand is nonpositive. The Walsh calculation gives 16 because each quartic has singleton character sum 9 − 2·4 = 1.

Finally any edge containing i has three distinct neighbors through i, one for each triple containing i. Thus every coordinate belongs to at least four edges. Counting incidences forces equality everywhere. Any two edges sharing a vertex therefore share at least three vertices. Sharing an edge is transitive on coordinates. Indeed, if edges S,T meet at j, take i in S outside T and k in T outside S. An edge R extending S minus j other than S contains i, meets T, and misses j. It must contain k, since it shares at least three vertices with T. Every class has at least five vertices, so on nine vertices there is just one class. But the four edges through a vertex cover at most seven vertices, since each after the first adds at most one. This contradiction excludes 18.

For the restricted theorem Z = 0 implies ∑ q = 27 + A. Each nonzero q contributes at most one. Equality needs A = 0 and every nonzero q equal to one, and these conditions suffice.

## Why 19 fails

The one remaining unit of slack first forces the odd Walsh spectrum to vanish. At the putative endpoint there must be eleven single and eight double quartic coefficients. Every vertex is covered by a positive even number of the eleven singles, and every triple has even coverage. Two adjacent vertices of degree four force the five faces on five vertices. Deleting those faces leaves a six-edge cycle, which is impossible by the same argument. See the [complete argument](https://github.com/Svyable/500/blob/df35cd246da2db8fc28ca99e9e7c15f1cc09db0b/research/four-bias/Beyond19.md).

## Context and priority

[Tao's degree–sensitivity catalogue, 37a](https://teorth.github.io/optimizationproblems/constants/37a.html) records the classical composition and the degree-four sensitivity ceiling, including [Koshta's certificate](https://github.com/DennisKoshta/c37-degree-sensitivity-certificate). These are prior results. Related integral Fourier energy arguments appear in the [degree-six project](https://github.com/YCTS-otree/boolean-degree-six-bound). This work continues the [two-layer inequalities](https://github.com/Svyable/500/tree/4358f44e6de54ed886b259f1844965dfd3710113/research/four-bias). The arithmetic of the odd quartic support excludes the former equality case. A search for prior work on fully sensitive functions, quartic support, and maxonomials did not locate the same bound. Priority is unconfirmed. The result leaves the unrestricted exponent unchanged.

## Verification

The [development](https://github.com/Svyable/500/tree/df35cd246da2db8fc28ca99e9e7c15f1cc09db0b/research/four-bias) includes a further disjoint-block corollary and negative controls. This standalone Apache-2.0 port uses Lean and Mathlib 4.35.0. The declarations compared are `twenty`, `restricted`, `witness`, `anchor`, `fourProfiles` and `ones9_invariant`. Both files contain the same proofs so that neither file needs admissions. The challenge is long for that reason. Comparator checks alignment and acceptance by the kernel. It supplies no independent mathematical assessment of novelty.

    cd quartic-support
    lake exe cache get $(awk '/^public import Mathlib[.]/ {print $3}' Solution.lean)
    lake comparator

Codex developed the proof and formalization under Sven Hardy Benson's research request. Exploratory searches supplied no trusted input to Lean.
