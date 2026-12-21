# Erdős 278(i) · Maximum coverage by prime digits

[Digit.lean](Digit.lean) gives an exact recursion from the moduli and a sharp
local pruning criterion. [Spectrum.lean](Spectrum.lean) separately counts
every coverage level. The recursion never evaluates the subset polynomial.

## The rule

Start with one row containing all indices and the common period $L$.
Process its prime factors with multiplicity, in any order. At digit $p$ call
an index active if $p$ divides its current modulus. Join two distinct active
indices if they occur together in some current row.

1. Color the active indices with at most $p$ colors. Record the graph edges
   whose endpoints get the same color.
2. Keep one coloring per **inclusion-minimal** recorded edge set. Different
   incomparable sets can matter even if one has fewer edges.
3. For a retained coloring replace every row by $p$ rows, one per color.
   Carry inactive indices into all children. Each active index goes only
   to its own color. Divide every active modulus by $p$.
4. Recurse on the entire collection of children together. Take the largest
   returned count. At the end count nonempty rows with multiplicity.

Divide the resulting count by $L$. This is the maximum natural density.
In particular the empty family returns zero. `structural_max` handles any
finite indexed family, including repeats, and any positive common period.
`maximum` specializes to the original finite set with only positivity assumed.

## Why it works

Write the current period as $pM$ and let $q$ be the product of inactive moduli.
The map $(r,x)\mapsto qr+px$ modulo $pM$ is bijective. Reduction modulo $p$
recovers $r$, then cancellation recovers $x$ modulo $M$. For an active modulus
the first digits must agree and the remaining test uses the divided modulus.
For an inactive modulus the first digit drops out and $p$ cancels. Thus a
single future assignment must work simultaneously in all rows. The bijection
also lifts each optimizing digit choice back to an ordinary residue vector.

Fix a row and any set of indices passing the remaining tests. A surviving
inactive index covers all $p$ children. Otherwise the gain is the number of
distinct colors among surviving active indices. Removing collisions without
creating any can only increase this count. The finite descending argument in
`refine_digit` and the induction in `optimal` justify discarding all other choices.

**The converse for mixtures.** Suppose a probability mixture of colorings
matches or beats a target on every row and every residual hit mask. Test a pair
that the target separates in that row. Its gain is two, the absolute maximum
on that pair. Every positive-weight member must also separate it. Hence every
member of the support individually dominates the target. The converse follows
by averaging. This is `mixture_iff`. In particular, `universal_iff` says that a
single coloring wins all such tests exactly when it is proper. Universal tests
allow arbitrary masks. Some may be impossible for a particular remaining
arithmetic instance, so further instance-specific pruning can be possible.

## Examples and independent replay

| Moduli | Maximum | Period |
| --- | ---: | ---: |
| 2, 6, 10 | 11/15 | 30 |
| 2, 4, 6, 12 | 11/12 | 12 |
| 6, 10, 15, 30 | 11/30 | 30 |
| 3, 6, 15, 21 | 127/210 | 210 |

For $2,4,6,12$ the first binary digit acts on a complete graph on four
vertices. Its seven nontrivial unlabelled bipartitions survive. At the next
binary digit only 4 and 12 remain active. Whether or not they still share a
row, a proper coloring exists, so one representative suffices.

Run `python3 digit.py` for an independent implementation using unlabelled
partitions and weighted rows. It compares both prime orders with direct search
on all 794 subsets of size at most four from 1 through 12 and five further
families. The Python optimizations are tested separately. The Lean recursion
is noncomputable and proves the value and attainment. No running-time
improvement over previous algorithms is claimed.

## Prior work and limits

* [Onishi, v1.2](https://github.com/yoshiyoyoyo44/erdos278/blob/66ff46ad30c302a0fcc19a2fb22d58a87eebf2cb/paper/main.tex#L390-L428)
  already characterizes the optimum by digit separation and reaches all
  realizable graphs. The distinction here is the prefix-dependent order on
  collisions and the use of only minimal sets. Digit decomposition, graph
  encoding and exact optimization have prior art.
* [Cambie, equations (2) and (3)](https://arxiv.org/pdf/2508.18270)
  treats a common prime followed by coprime factors via balanced partitions.
  The recursion allows overlapping remaining moduli and mixed active and
  inactive classes. It does not circumvent the hardness result for lists.
* [Schroeder, Theorem 6.1 and Proposition 6.2](https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf)
  already gives convex pruning for fused coordinate profiles. Our pair test
  characterizes that comparison for a single digit conditioned on current
  rows. We draw no conclusion about mixtures of fused groups. Priority for
  this specialization and acceptance of a historical resolution are open.

## The covered-density polynomial

Target: [Formal Conjectures #11029](https://github.com/google-deepmind/formal-conjectures/pull/11029).
The answer below uses only the moduli. It gives the full distribution and involves
no optimization over joint residue choices. The direct expansion has $2^L$ terms,
so it may be much more expensive than enumerating residue vectors. No claim of
efficient computation, priority or community acceptance is intended.

### Formula

Take $L=\operatorname{lcm}(A)$, with empty lcm 1, and $D=\{0,\ldots,L-1\}$.
Let $r_n(S)$ count the distinct residues of $S$ modulo $n$. Form

$$
P_A(X)=\sum_{S\subseteq D} X^{L-|S|}(1-X)^{|S|}
  \prod_{n\in A}(n-r_n(S)).
$$

**The maximum covered natural density is $\deg(P_A)/L$.**
In fact $[X^k]P_A$ counts the residue vectors giving density $k/L$.
For example, $A=\{2,4,6,12\}$ gives
$72X^6+72X^7+96X^8+156X^9+156X^{10}+24X^{11}$.
The maximum is $11/12$, attained 24 ways. For the empty family the polynomial is 1.

### Proof

For each modulus, exactly $n-r_n(S)$ choices miss every point of $S$.
Lean writes this factor as a sum of zero-one tests over a single modulus.
Expand the product and reverse the summations. For a fixed residue vector let
$U$ be the missed points. Only subsets of $U$ contribute, giving

$$
\sum_{S\subseteq U}X^{L-|S|}(1-X)^{|S|}
=X^{L-|U|}\prod_{x\in U}(X+(1-X))=X^{L-|U|}.
$$

Every vector therefore contributes one monomial with positive unit coefficient.
The leading exponent is attained and bounds all covered counts. Reduction of
arbitrary integer residues preserves coverage, and periodicity gives density by
division by $L$. The argument works for any positive common period and finite
indexed family, including repetitions.

## Replay and scope

[Spectrum.lean](Spectrum.lean) contains the periodicity argument excerpted from
[AItoBit's Apache-2.0 source](https://github.com/AItoBit/erdos278-palomar/blob/64243d09d74a91c470567346fb9f09afe1c8c508/CongruenceCovering.lean)
and the subset expansion, histogram and maximum proof. The declarations reproduce
the definitions and target locally. The file does not import the upstream conjecture.
See [the workflow](../../.github/workflows/erdos278.yml) for the mathlib pin.
Run `python3 check.py` for an independent small-period comparison.

[Problem context](https://erdosproblems.ai/wiki/problems/covering_systems/E0278)
includes Onishi's graph optimization claim and Cambie's discussion of the scope
of the question. The result here addresses the literal value question.
