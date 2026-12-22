# Integer piles and stability of square packings

Two variants inspired by [Terence Tao's account of Erdős #1026 and #106](https://terrytao.wordpress.com/2025/12/08/the-story-of-erdos-problem-126/). The coin game and the weighted rank packing are from that account (in particular the square connection credited to Lawrence Wu). The continuous constants are known. These arguments concern the finite coin correction and a quantitative stability estimate. No priority claim.

## 1. The coin game has a square-root remainder

Alice lays out $k^2$ nonnegative integer piles of total $N=k^2 B+r$, where $k≥1$ and $0≤r<k^2$. Bob takes a weakly increasing or weakly decreasing subsequence, maximizing its sum $S$. Put $C=k(k-1)/2$, $A=C+k$. If $B≥(2k(k+1)+3)A$, then

$$\min S=kB+C+\lceil\sqrt r\rceil.$$

The threshold is sufficient. At $k=2$, the piles $(2,1,1,2)$ give $S=4$ while the formula gives 5. Ties matter. This is a discrete variant of the game, with no distinctness restriction.

**No long chain.** Suppose $S≤kB+A$. Let $u_i,v_i$ be the maximum increasing and decreasing sums ending at pile $x_i$, with both directions weak. The half-open squares with upper right corners $(u_i,v_i)$ and sides $x_i$ fit in $[0,S]^2$. For any earlier pile, one of its two maximizing subsequences can be extended by the current pile, separating that pair along one axis. Thus
$$\sum (B-x_i)^2≤ S^2-k^2B^2-2Br ≤ 2kBA+A^2.$$
A monotone subsequence of length $k+1$ would have total deficit at least $B-A$. By Cauchy this implies $(B-A)^2≤(k+1)(2kBA+A^2)$, impossible since $B[B-(2k(k+1)+2)A]≥BA>kA^2$.

**The rank grid.** Index each pile by the two longest weak monotone lengths ending there, each minus one. Any earlier pile has strictly smaller rank in at least one coordinate, so the pairs fill the entire $k$ by $k$ grid. Within a fixed first rank $i$, chronological order strictly decreases in value and increases in second rank $j$. Within fixed $j$ it strictly increases in value and in $i$. Thus the entries $x_{ij}$ rise by at least one going up in $i$ or down in $j$.

Subtract the slope. Write $x_{ij}=b+i-j+y_{ij}$ with $b=\min(x_{ij}-i+j)≤B$. The nonnegative integers $y$ increase weakly in both preferred directions. Their sum is $Qk^2+r$ for $Q=B-b$. On each of the two maximal edges $i=k-1$ and $j=0$, their sum is at most $S-kb-C$ because each edge is monotone.

**Count layers.** Suppose $S≤kB+C+t$ for an integer $0≤t<k$. For each positive level of $y$, let $a,b'$ count the occupied cells along the two maximal edges. The level occupies at most $ab'≤(a^2+b'^2)/2$ cells by projection. Each edge has total count at most $Qk+t$. Each list of counts therefore has sum of squares at most $Qk^2+t^2$, by transferring units from a smaller partial count to a larger one until one is zero or full. Hence $r≤t^2$. Also $S≥kB+C$ by summing the row bounds $S-k(k-1-i)$ over $i$. This proves the lower bound, since any smaller payout than claimed would give such a $t$ (and satisfy the initial cap).

**Attainment.** Start with $B+i-j$. In the corner $i≥k-s$, $j<s$, where $s=\lceil\sqrt r\rceil$, add one to the first $r$ cells ordered by decreasing $i$, breaking ties by increasing $j$. Read all cells by increasing $i+j$ with arbitrary tie order. A weakly increasing subsequence must strictly increase in $i$, since failing to do so strictly increases $j$ and decreases the value. Likewise a decreasing one strictly increases in $j$. Their sums are bounded by the corresponding maximal edges, each at most $kB+C+s$. All piles are positive. For example $k=3$ and $r=5$ give $3B+6$.

## 2. Linear stability for axis-parallel packing

Pack $k^2$ positive squares of sides $x_i$ with disjoint interiors into a square of side $D$, all axes parallel, $k≥2$. Set $δ=kD-\sum x_i≥0$. Then

$$\sum_i(x_i-D/k)^2 ≤ 4(k+1)δ^2.$$

If neither coordinate admits a chain of $k+1$ successive disjoint-interior projections, replace $k+1$ by $k-1$. These bounds hold for real lengths. The point is linear control of the Euclidean distance by the deficit even as the deficit tends to zero. Area alone gives a squared distance bound of $2Dδ/k$.

Set $d_i=kx_i-D$ and $E=\sum d_i^2$. Scaling by $k$ gives sides $D+d_i$ inside a square of side $kD$, so $E≤2kδD$. If a chain has $k+1$ members, their negative deviations sum to at least $D$, whence $D^2≤(k+1)E$. Combining gives the first bound after division by $k^2$.

Otherwise fix the two strict orders of separated projections (touching allowed). Put $t=\min(D,\sqrt{(k-1)E})$. Use sides $t+d_i$ inside side $kt$. These are nonnegative. Every chain of length $k$ has nonpositive deviation sum by original feasibility. Every shorter chain of length $m$ has deviation sum at most $\sqrt{mE}≤t$ when $t<D$, so fits as well. For $t=D$ use the original packing. In each axis place each left endpoint at the largest total new length of any chain strictly preceding it, allowing the empty chain. The chain bounds keep every endpoint inside, and every pair remains separated in at least one axis. Area now gives $E≤2kδt$, yielding $E≤4k^2(k-1)δ^2$, including $E=0$. This compression also applies to the weighted rank squares in the first proof when all piles are positive.

## Verification boundary

Run `bash verify.sh` with the pinned Lean and Python 3. Only Init is imported. The formal results are arithmetic implications. The rank and geometric constructions, layer projection, and general attaining sequence above are written proofs. The integer packing lemma uses descent in place of a real square root. Its Safe predicate tests all short lists with the energy budget, including singletons for nonnegativity. The original area bound covers the uncompressed endpoint.

* `CoinSquare.coins` proves the divisible lower bound from the grid or long-chain data.
* `CoinSquare.remainder` proves the sharp remainder obstruction from the two layer counts.
* `CoinSquare.packing` and `CoinSquare.stability` prove the energy estimates from the stated chain or compressed area hypotheses for integer data.

The script checks axioms and replays both modules, then requires a strict-inequality mutation to fail and tests finite examples. No end-to-end Lean or registry claim.
