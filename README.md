# Integer piles and stability of square packings

The two statements are in [Solution.lean](Solution.lean). Their common tool is a pair of orders covering all pairs of objects. The maximum weight strictly preceding an object in each order gives the coordinates of a square whose side is the object's weight. Comparable objects are separated in one coordinate. Lean proves the resulting area inequality for real weights by computing the measure of a disjoint union of half-open rectangles.

## A finite correction to the monotone coin game

Arrange $N=k^2 B+r$ coins in $k^2$ ordered piles, allowing empty piles and ties. Take $k≥1$, $0≤r<k^2$, $C=k(k-1)/2$ and $B≥(2k(k+1)+3)(C+k)$. If Bob takes a weakly increasing or weakly decreasing subsequence, the smallest possible value of his best payout is

$$kB+C+\lceil\sqrt r\rceil.$$

The theorem uses the least attainable cap over integer-valued sequences with nonnegative entries. The formula for the last term is zero at zero and one plus the integer square root of $r-1$ otherwise. The threshold is sufficient. Four piles $(2,1,1,2)$ would give 5 under unrestricted extrapolation, but pay at most 4.

**Force a grid.** Suppose a cap $S$ beats the formula. Put $A=C+k$. The square construction with the two monotonicity orders gives $\sum x_i^2≤S^2$. Thus $\sum(B-x_i)^2≤2kBA+A^2$. Any monotone subsequence of length $k+1$ has total deficit at least $B-A$. Cauchy would imply $(B-A)^2≤(k+1)(2kBA+A^2)$, contrary to the threshold.

Index each pile by the numbers of predecessors on its longest increasing and decreasing subsequences. Both are below $k$. No pair repeats, so the resulting grid is full. With coordinates $i,j$ starting at zero, entries increase strictly with $i$ and decrease strictly with $j$.

**Read two edges.** Put $y_{ij}=x_{ij}-i+j+k$. Integrality makes these nonnegative and monotone in both preferred directions. Write $a_i=y_{i0}$ and $b_j=y_{k-1,j}$. The two edge sums are each at most $S-C+k^2$ and $y_{ij}≤\min(a_i,b_j)$. Summing just the first bound on cells gives $S≥kB+C$.

Write $t=S-kB-C$ and $Q=B+k$. At each positive integer height the occupied area is at most the product of the two edge counts, hence at most half their sum of squares. Each edge has total count at most $Qk+t$. Concentrating these counts into full layers of size $k$ and a last partial layer gives squared sum at most $Qk^2+t^2$. Consequently $Qk^2+r=\sum y_{ij}≤Qk^2+t^2$, contradicting $t<\lceil\sqrt r\rceil$. This last grid argument works at any budget when the length restriction holds.

**Attain the bound.** Read $B+i-j$ in row-major order. Put $s=\lceil\sqrt r\rceil$. Add one to the cells with $k-1-i<s$, $j<s$ and $s(k-1-i)+j<r$. Division with remainder counts exactly $r$ such cells. An increasing subsequence uses distinct rows, a decreasing one distinct columns. The edge maxima bound both payouts by $kB+C+s$.

## Stability with coefficient 4k

Pack $k^2$ positive, axis-parallel squares of sides $w_i$ in a square of side $D$. Touching is allowed. Set $b=D/k$, $δ=kD-\sum w_i$ and $E=\sum (w_i-b)^2$. Then

$$E≤4kδ^2.$$

The base area bound is $E≤2bδ$. The improvement controls the Euclidean deviation linearly in the deficit. We do not assert optimality of the coefficient.

**Compress.** Suppose $E>4kδ^2$ and set $t=\sqrt{kE}$. If $t≥b$, the base area bound already contradicts the assumption. Otherwise try the sides $w_i-b+t$ in a square of side $kt$. These are nonnegative. Preserve the original orders of disjoint horizontal and vertical projections. Each chain of length $k$ fits by the old bound. A shorter chain has total deviation of absolute value at most $t$ by Cauchy, so it also fits.

**Account for the complement.** A chain $U$ of length $k+1$ would have deviation sum at most $-b$. Pair the full deviation vector with $k\mathbf1_U-\mathbf1$, whose squared norm is $k^3-2k$. Its scalar product is at most $-kb+δ$. But

$$(kt-δ)^2>(k^3-2k)E,$$

since $2kδ<t$ and $t^2=kE$. This contradicts Cauchy. Keeping the complement in this step improves the earlier coefficient $4(k+1)$ to $4k$.

The two orders now produce a new packing, hence $E≤2tδ$, the desired contradiction. The argument in `Piles.order_stability` also works directly for two strict partial orders that cover every pair and have chain sums bounded by $kb$.

## Sources and novelty audit

* [Terence Tao, The story of Erdős problem #1026](https://terrytao.wordpress.com/2025/12/08/the-story-of-erdos-problem-126/) describes the discrete game and the limiting real extremum, including Boris's construction and the square-packing connection credited to Lawrence Wu. The finite fixed-total formula here permits ties and uses weak monotonicity.
* [Formal Conjectures #1026](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean) concerns the real problem. No resolution of a new continuous constant is claimed.
* [Baek, Koizumi and Ueoro](https://arxiv.org/abs/2411.07274) address the maximum total side for $k^2+1$ axis-parallel squares. The present stability estimate is for $k^2$ squares. Rotations are excluded.
* [Earlier Svyable argument](https://github.com/Svyable/500/blob/3325bc4aff17e83fb58f81412c9c7124fded2ed9/novel/coin-square/README.md) gives the finite formula and weaker stability estimate with only the arithmetic formalized. The attaining construction here uses a different reading order.

Searches for discrete integer budgets, weighted monotone subsequences, and quantitative near-equality in axis-parallel total-side packing did not identify a matching result. This is a limited search, with no claim of priority or external peer review.

## Reproduction and Palomar

Use Lean 4.35.0 and the committed Mathlib manifest. Run `lake exe cache get`, then `lake env bash verify.sh`. The script compiles with warnings fatal, checks both transitive axiom lists, runs examples and a strict-inequality negative control, exports both roots with Lake's primitive targets and runs Lake Comparator on the exports.

Use the root project and [comparator.json](comparator.json) with the full commit SHA. Both statements are selected together. [Challenge.lean](Challenge.lean) is self-contained over Mathlib and repeats the proofs so that no admission is required. Its last namespace gives the compared statements. [Development.lean](Development.lean) supplies the same arguments to the independently compiled Solution module. This checks statement identity and proof acceptance, without providing an independent second mathematical argument. Hosted Palomar verification and registration are separate.

Sven Hardy Benson directed the project. An OpenAI Codex agent developed the arguments, Lean code, tests and documentation. See [formalization.yaml](formalization.yaml) for scope and provenance.
