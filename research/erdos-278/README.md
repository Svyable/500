# Erdős 278(i) · The covered-density polynomial

Target: [Formal Conjectures #11029](https://github.com/google-deepmind/formal-conjectures/pull/11029).
The answer below uses only the moduli. It gives the full distribution and involves
no optimization over joint residue choices. The direct expansion has $2^L$ terms,
so it may be much more expensive than enumerating residue vectors. No claim of
efficient computation, priority or community acceptance is intended.

## Formula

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

## Proof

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
