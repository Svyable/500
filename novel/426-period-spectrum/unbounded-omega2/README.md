# Unbounded maximal compatible families at $\omega(m) = 2$

This result answers the follow-up question from the
[four-cycle counterexample](../four-cycle/README.md) (`#223`):
The number of maximal compatible subfamilies exceeds
$\omega(m)$ at $m = 14$ ($\omega(14) = 2$). It is **unbounded** even with
$m = 14$ fixed.

The period is shared by every subfamily tested for a given $k$ and varies with $k$.
This concerns the unrestricted follow-up to Atlas #426 and #404.

## Construction

Define a Sylvester-like sequence of pairwise coprime moduli all congruent
to $1 \pmod{14}$:

$$Q_0 = 1, \qquad q_n = 14 Q_n + 1, \qquad Q_{n+1} = Q_n q_n.$$

For any $k \in \mathbb{N}$, set the period $P_k = 14 Q_k$ and shifts
$s_{k,j} = P_k / q_j = 14 (Q_k / q_j)$ for $0 \le j < k$. Take the $2k$ tiles

$$A_{j,u} = \{Q_k i + s_{k,j}\,\mathbf{1}_{u \mid i} : 0 \le i < 14\},
\qquad 0 \le j < k,\quad u \in \{2, 7\}.$$

Every tile has cardinality $14$ (via `Fin 14`), represents all residues modulo
$14$ exactly once, and all $2k$ tiles are pairwise distinct (`distinct`).

## Classification

A subfamily $S \subseteq \mathrm{Fin}\,k \times \mathrm{Bool}$ admits a common
integer complement $C$ of **least** period $P_k$ if and only if $S$ contains
at most one tile from each pair $\{(j,2), (j,7)\}$ (`pattern`).
Hence the maximal compatible subfamilies are in exact bijection with
$\mathrm{Fin}\,k \to \mathrm{Bool}$ (`maximal_iff`, `unbounded_facets`), giving
exactly $2^k$ maximal compatible families at size $m = 14$ ($\omega(14) = 2$).

- **Obstruction (`forced`, `not_both`):** For any common complement $C$ of
  $A_{j,2}$ and $A_{j,7}$, covering $x + s_{k,j} + Q_k$ with $A_{j,7}$ forces
  $C(x) \implies C(x + s_{k,j})$. Iterating $q_j - 1$ times under period $P_k$
  makes $s_{k,j} = P_k / q_j$ a period of $C$, contradicting minimality of
  $P_k$ since $q_j \ge 15$.
- **Realization (`mark_least`, `family_works`):** For every
  $\sigma : \mathrm{Fin}\,k \to \mathrm{Bool}$, write $\sigma_j = 2$ for false and $7$ for true, and define
  $$f_\sigma(x) = \sum_{j=0}^{k-1} \sigma_j\,\mathbf{1}_{q_j \nmid x},
  \qquad C_\sigma = \{x \in \mathbb{Z} : 14 \mid x - f_\sigma(x)\}.$$
  Because $q_\ell \mid s_{k,j}$ for $\ell \ne j$, shifting by $s_{k,j}$
  preserves $f_\sigma$ modulo $\sigma_j$, allowing unique decoding (`decode`).
  By the Chinese Remainder Theorem (proved via Bézout's identity in core Lean)
  and the avoidance lemma on $\{1,2\}$ (valid since every $q_j \ge 15 \ge 3$),
  every period $t$ of $C_\sigma$ is divisible by every $q_j$ and by $14$, hence
  by $P_k$.

## Verification

Run `bash check.sh` with Lean 4.36.0. [Unbounded.lean](Unbounded.lean) imports
only Lean core (`Init`), passes `-DwarningAsError=true`, `leanchecker --verbose`,
an axiom audit confirming only standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), an independent Python check (`unbounded_check.py`), and a
negative control confirming Lean rejects claiming both tiles at the same
coordinate $j$ are compatible at least period $P_k$.
