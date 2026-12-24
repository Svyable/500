# Cubic order of the uniform integer threshold

Consider the weakly monotone coin game on $k^2$ nonnegative integer piles, with ties and empty piles allowed. Let $B_k$ be the least nonnegative integer block index from which the formula

$$
kB+\binom{k}{2}+\lceil\sqrt r\rceil,\qquad N=k^2B+r,\quad 0\le r<k^2,
$$

holds for every block and residue. [Order.lean](Order.lean), `Piles.cubic_order`, gives for $k\ge131$

$$
k^3/1728 < B_k \le 2^{30} k^3.
$$

The upper bound holds for $k\ge2$. The constants leave considerable room. The order concerns the block index, so the corresponding total at the start of the block has order $k^5$. This is the fixed-total refinement of the solved square case of Erdős #1026. The stronger bound implies the intermediate exponent directly in `Piles.ten_thirds`.

## Reduction

See [GENERAL.md](GENERAL.md) for the cubic lower construction. For the upper bound use the reflected square packing and notation of [SLICE-PROOF.md](SLICE-PROOF.md), sections 1–8. In particular $S=kB+A$ with $0\le A\le k^2$, $E=\sum_i(w_i-B)^2$, and $H=S^2-\sum_i w_i^2$. The packing argument builds on the weighted square inequality of [Tidor, Wang and Yang](https://arxiv.org/abs/1608.04153). A counterexample yields

$$
B^2\le8kE,\qquad E+H\le Bk^2(k-1)+3Bk^2.
$$

For $B\ge 2^{30}k^3$ every side lies between $B/2$ and $2B$. On a line let $g$ denote uncovered length, $V$ the sum of absolute deviations from $B$, and $v$ the sum of squared deviations over the tiles hit. Call the line regular when $g,V\le U=\lfloor B/8\rfloor$.

## Compare at the same point

[Signed.lean](Signed.lean) defines a field $f=w_i-B$ on tile $i$ and zero on holes. In either direction it decreases weakly between any two occupied points on a line, even if there are holes between them. At a missing endpoint charge $B$. The signed sum $F$ along any line satisfies

$$
|F-BA|\le e=1024(Bg+4kv).
$$

Indeed a regular line meets exactly $k$ squares and $F=B(A-g)+v$. On an irregular line either $8g>B$ or $8V>B$. Use $V^2\le4kv$ and $|F|\le 2BV$. In either direction $\sum e\le1024(BH+8kBE)$.

Fix a regular row $z$ and set $p(x)=\mathrm{sign}(f(x,z))$, choosing $+1$ at zero. On a comparison row $y$, write $a=f(x,z)$ and $b=f(x,y)$. For $y\le z$ we have $a\le b+d$, where $d$ charges $B$ per missing endpoint. Thus

$$
|a|\le p(x)b+(b-a)+2d.
$$

For $y\ge z$ replace $b-a$ by $a-b$. The sign of that difference is chosen once for the entire row. Sum over $x$. The left side is at least $BV_z/2$, the summed difference costs at most $e_y+Bg_z+UV_z$, and the missing endpoints cost $2B(g_y+g_z)$. Since $6U<B$, this gives

$$
BV_z\le4\sum_x p(x)f(x,y)+12e_y+12Bg_z.
$$

Now sum in $y$ and use the signed bound on each column. This is [Collective.lean](Collective.lean), `collective`. It gives every regular row with $g_z\le 2k^2$ the common tolerance

$$
g_z,V_z\le T=2^{18}(k^2+\lfloor E/B\rfloor+1).
$$

The argument also applies to columns. In particular $6T<B$ by the original energy budget.

## Count expensive lines at half weight

[Half.lean](Half.lean) uses all regular rows in the fine core (the central $B-4T$ positions of each block), and similarly all regular columns there. Give full weight to a line satisfying $g,V\le T$ and half weight to every remaining regular line in the core.

* Every full-weight line covers the entire perpendicular fine core. A hole counted in both directions therefore receives two half charges. Formally, average the two applications of `joint` with exchanged axes.
* On the full-weight lines use the gap bins of width $k$ from [Count.lean](Count.lean). Every half-weight line has $g>2k^2$, hence contributes at least the entire baseline $k^2$ per line in that bin estimate.

This removes the loss from discarding high-gap regular lines. Charge irregular lines only at coarse tolerance $U$. The result is

$$
B^2 k^2(k-1)\le(B+32k^2)H+4096k^3 E+10k^3TB.
$$

## Cancellation

Subtract the last inequality from the original budget multiplied by $B$. Using $H\le3Bk^3$ and $TB\le2^{18}(2Bk^2+E)$, [Scale.lean](Scale.lean) absorbs the terms in $k^3E$ to get $E\le8Bk^2$. Thus $B\le64k^3$, contradicting the assumed scale. The grid reduction finishes the proof.

The mathematical argument and Lean code were developed with OpenAI Codex under Sven Hardy Benson’s direction. No priority claim is made.
