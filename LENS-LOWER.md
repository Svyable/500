# Three-band lens: $B_k \ge k(k-1)(k-2)$

Let $B_k$ be the least uniform block index of the integer coin game, as in [CUBIC-ORDER.md](CUBIC-ORDER.md): from $B_k$ on, every total $N=k^2B+r$ with $0\le r<k^2$ has least monotone cap $kB+\binom{k}{2}+\lceil\sqrt r\rceil$.

[Lens.lean](Lens.lean), `Piles.lens_lower`, proves that for every $k\ge3$

$$
B_k \ge k(k-1)(k-2).
$$

Formally: `Uniform k b → (k:ℤ)*(k-1)*(k-2) ≤ b`. This holds for all $k\ge3$ with no size cutoff. It improves the branch's lower bound $B_k>k^3/18$ (odd $k$) and $B_k>k^3/27$ (even $k$), proved for $k\ge131$ in `tight_cubic_bracket`. With `tight_cubic_uniform` ($B_k\le4096k^3$) the leading constant of $B_k/k^3$ now lies in $[1,4096]$.

## The word

Write $k=j+3$, $a=j+1$, $g=a^2$, $M=(j+3)(j+1)$, and

$$
H=(j+3)M,\qquad L=(j+1)M+j+1,\qquad c=(j+2)M-1.
$$

The $k^2=4j+8+g$ piles, in order, are

1. $H$;
2. $j+2$ low piles $L, L-1, \dots, L-j-1$;
3. $j$ high piles $H+1, H+2, \dots, H+j$;
4. the $a\times a$ staircase $c+\lfloor m/a\rfloor-(m \bmod a)$, $0\le m<g$;
5. $H+j+1$ and $L-j-2$;
6. $j$ high piles $H+j, H+j-1, \dots, H+1$;
7. $j+2$ low piles $L-j-1, \dots, L$;
8. $H$.

The three value bands are the low piles near $L$, the staircase near $c$, and the high piles near $H$. Each weakly increasing or weakly decreasing subsequence has total at most

$$
S=(j+3)(j+2)M+\binom{j+2}{2},
$$

and the pile total $N$ satisfies $N+k\binom{k}{2}=kS+1$ and $N=k^2\bigl(k(k-1)(k-2)-1\bigr)+k+1$. If the uniform formula held from some $b<k(k-1)(k-2)$, the threshold test (`threshold_test`) would give $N+k\binom k2\le kS$, a contradiction.

## Proof outline in Lean

* `lens_up`, `lens_dn`: every up-chain and down-chain of the word, read by position, stays within $S$. The proof splits each chain by band and bounds each band by an injective key (`keysum`, `run_up`, `run_dn`), the label argument of Seidenberg's proof of Erdős–Szekeres.
* `grid_up`, `grid_dn`, `gridv_sum`: the staircase block. Its total comes from `stair_game`.
* `lens_sum`: the pile total, band by band.
* `cap_of`: transfers the position bound to `Cap` on `Fin (k*k)`.
* `lens_lower`: the theorem.

All nine audited declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or `ofReduceBool`.

[check-lens.py](check-lens.py) rebuilds the word for $k=3,\dots,22$ with no Lean computation, computes the heaviest monotone subsequences by dynamic programming, and checks the cap and both identities.

## What remains

The sharp constant $\lim B_k/k^3$, if it exists, is open between $1$ and $4096$. This family gives exactly $k(k-1)(k-2)$ and no more, so any further lower gain needs a different word. The upper constant 4096 comes from the packing argument in [TIGHT-UPPER.md](TIGHT-UPPER.md) and has not been optimized here.

## Credit

The staircase block and threshold test are the branch's own (Sven Hardy Benson with OpenAI Codex; see [OPTIMIZED-CORNER.md](OPTIMIZED-CORNER.md)). The key-injection bounds follow Seidenberg's labeling proof of the Erdős–Szekeres theorem. The upper bound rests on the weighted square inequality of Tidor, Wang and Yang, [Corollary 3.5](https://arxiv.org/abs/1608.04153). The construction and Lean proof here were developed with Claude under Sven Hardy Benson's direction. No historical priority is claimed.
