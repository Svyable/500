# Exact payouts in the integer monotone game

## Cubic order of the least uniform threshold

This research branch builds [Order.lean](Order.lean) separately from the four package exports. For $k\ge131$, the least uniform block threshold satisfies $k^3/1728 < B_k \le 2^{30}k^3$. See the [proof and dependency guide](CUBIC-ORDER.md) and [replay workflow](.github/workflows/slice.yml). The calculation uses weak monotonicity with ties and empty piles.

## Original package

The four statements are in [Solution.lean](Solution.lean). Their common tool is a pair of orders covering all pairs of objects. The maximum weight strictly preceding an object in each order gives the coordinates of a square whose side is the object's weight. Comparable objects are separated in one coordinate. Lean proves the resulting area inequality for real weights by computing the measure of a disjoint union of half-open rectangles.

## An exact finite form of the monotone coin game

Arrange $N=k^2 B+r$ coins in $k^2$ ordered piles, allowing empty piles and ties. Take $k≥1$, $0≤r<k^2$, $C=k(k-1)/2$ and $B≥(2k(k+1)+3)(C+k)$. If Bob takes a weakly increasing or weakly decreasing subsequence, the smallest possible value of his best payout is

$$kB+C+\lceil\sqrt r\rceil.$$

The theorem uses the least attainable cap over integer-valued sequences with nonnegative entries. The formula for the last term is zero at zero and one plus the integer square root of $r-1$ otherwise. The threshold is sufficient. Four piles $(2,1,1,2)$ would give 5 under unrestricted extrapolation, but pay at most 4.

**Force a grid.** Suppose a cap $S$ beats the formula. Put $A=C+k$. The square construction with the two monotonicity orders gives $\sum x_i^2≤S^2$. Thus $\sum(B-x_i)^2≤2kBA+A^2$. Any monotone subsequence of length $k+1$ has total deficit at least $B-A$. Cauchy would imply $(B-A)^2≤(k+1)(2kBA+A^2)$, contrary to the threshold.

Index each pile by the numbers of predecessors on its longest increasing and decreasing subsequences. Both are below $k$. No pair repeats, so the resulting grid is full. With coordinates $i,j$ starting at zero, entries increase strictly with $i$ and decrease strictly with $j$.

**Read two edges.** Put $y_{ij}=x_{ij}-i+j+k$. Integrality makes these nonnegative and monotone in both preferred directions. Write $a_i=y_{i0}$ and $b_j=y_{k-1,j}$. The two edge sums are each at most $S-C+k^2$ and $y_{ij}≤\min(a_i,b_j)$. Summing just the first bound on cells gives $S≥kB+C$.

Write $t=S-kB-C$ and $Q=B+k$. At each positive integer height the occupied area is at most the product of the two edge counts, hence at most half their sum of squares. Each edge has total count at most $Qk+t$. Concentrating these counts into full layers of size $k$ and a last partial layer gives squared sum at most $Qk^2+t^2$. Consequently $Qk^2+r=\sum y_{ij}≤Qk^2+t^2$, contradicting $t<\lceil\sqrt r\rceil$. This last grid argument works at any budget when the length restriction holds.

**Attain the bound.** Read $B+i-j$ in row-major order. Put $s=\lceil\sqrt r\rceil$. Add one to the cells with $k-1-i<s$, $j<s$ and $s(k-1-i)+j<r$. Division with remainder counts exactly $r$ such cells. An increasing subsequence uses distinct rows, a decreasing one distinct columns. The edge maxima bound both payouts by $kB+C+s$.

## Four piles at every budget

The uncorrected answer is $F(4B+r)=2B+1+\lceil\sqrt r\rceil$. Exactly four totals are exceptions.

| Total | Formula | Optimum | One attaining order |
|---:|---:|---:|---|
| 0 | 1 | 0 | 0,0,0,0 |
| 1 | 2 | 1 | 0,0,0,1 |
| 2 | 3 | 2 | 0,0,0,2 |
| 6 | 5 | 4 | 2,1,1,2 |

The smallest nonnegative integer $B$ for which all totals $N≥4B$ follow the formula is **2**. Seven already follows it. The general sufficient bound gives 45 in this case.

### What a monotone triple costs

For every positive integer cap $S$, the largest possible total **among arrangements containing a weakly monotone triple** is exactly

$$\left\lfloor(5S-2)/3\right\rfloor.$$

Take a monotone triple with entries $a,b,c$, omitted pile $d$ and total $N$. Every pair is monotone. Sum its three pair slacks with twice the triple slack.

$$5S-3N=\sum_{x\in(a,b,c)}(S-d-x)+2(S-a-b-c).$$

If the left side is zero or one, the triple is tight. Writing $m=S-d$, its sorted values are either $(m,m,m)$ or $(m-1,m,m)$. In the first case $d=2m$ and two of the small piles lie on the same side of $d$. Their triple with $d$ beats the cap. In the second case $d=2m-1$. Reverse time if necessary so that the selected triple runs in increasing order. If the two copies of $m$ are on the same side of $d$, they give an over-cap triple with it. If they straddle $d$, the order is $(m-1,m,d,m)$. For $m≥2$ the first three beat the cap. For $m=1$ the three ones do. This proves the sharp two-unit gap. Lean checks the order cases directly by integer arithmetic.

For $S≥7$, put $q=\lfloor S/3\rfloor$ and $L=\lfloor(5S-2)/3\rfloor$. Use

$$(L-S-q,\ S-q-1,\ q,\ q+1).$$

The second entry strictly exceeds the fourth and the first is at most the third. The first, third and fourth form the only monotone triple, and its sum and all pair sums fit. At caps 1 through 6 use $(0,0,0,1)$, $(0,0,0,2)$, $(0,1,2,1)$, $(2,1,1,2)$, $(1,3,1,2)$ and $(3,1,2,3)$ respectively.

### Finish the classification

Without a monotone triple, the rank grid from the general argument applies regardless of the budget. Equivalently $N≤2S-2$, with equality requiring odd $S$. Lean proves these two four-variable inequalities directly from the pair bounds and the excluded triples. Combining the two cases gives the lower bound in every residue class. Above seven the general attaining construction works already at $B≥2$. The proof gives small witnesses separately. The Python sweep through 48 is only a cross-check.

## Sources and novelty audit

* [Terence Tao, The story of Erdős problem #1026](https://terrytao.wordpress.com/2025/12/08/the-story-of-erdos-problem-126/) describes the discrete game and the limiting real extremum, including Boris's construction and the square-packing connection credited to Lawrence Wu. The finite fixed-total formula here permits ties and uses weak monotonicity.
* [Formal Conjectures #1026](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean) concerns the real problem. No resolution of a new continuous constant is claimed.
* [Earlier Svyable package](https://github.com/Svyable/500/tree/6452eb005ff5a261bc6ffc1e58e1b81ce351a944) proves the general sufficient-budget result alongside a separate packing estimate. The present standalone entry adds the complete four-pile classification, the optimal threshold and the sharp triple capacity. It preserves the original package separately.
* Sven Hardy Benson supplied the four exceptions, the threshold, his exhaustive check through 48 and the omitted-pile inequality. The agent sharpened the inequality to a sharp capacity formula and formalized the arguments under his direction. No historical priority or independent human review is claimed.

## Reproduction and Palomar

Use Lean 4.35.0 and the committed Mathlib manifest. Run `lake exe cache get`, then `lake env bash verify.sh`. The script compiles with warnings fatal, checks all four transitive axiom lists, runs examples and a strict-inequality negative control, exports all four roots with Lake's primitive targets and runs con-ron and Lake Comparator on the exports.

Use the root project and [comparator.json](comparator.json) with the full commit SHA. All four statements are selected together. [Challenge.lean](Challenge.lean) is self-contained over Mathlib and repeats the proofs so that no admission is required. Its last namespace gives the compared statements. [Development.lean](Development.lean) supplies the same arguments to the independently compiled Solution module. This checks statement identity and proof acceptance, without providing an independent second mathematical argument. Hosted Palomar verification and registration are separate.

Sven Hardy Benson directed the project. An OpenAI Codex agent developed the general argument, strengthened the four-pile bound and wrote the Lean code, tests and documentation. See [formalization.yaml](formalization.yaml) for scope and provenance.
