# The two-axis loss lemma for square pile counts

The target is the fixed-total integer game with weak monotonicity, ties and empty piles. We write $k$ for the side length, so there are $k^2$ piles. Let $B_k$ be the least uniform block threshold in Piles.Uniform. This concerns the discrete refinement of the solved square case of Erdős #1026.

**Lean result.** For $k\ge131$, Piles.eleven_thirds in [Eleven.lean](Eleven.lean) gives the same least threshold on both sides of
\[
  \lfloor(k-3)/2\rfloor^3 < 64B_k,\qquad B_k^3\le 2^{42} k^{11}.
\]
See [GENERAL.md](GENERAL.md) for the cubic construction and the previous quartic upper bound. Sections 1–9 below give the proof of the improved upper bound. Section 10 is a further written argument, outside the Lean theorem.

## 1. Start with the last possible losing cap

Write $N=k^2 B+r$, $0\le r<k^2$, $C=\binom{k}{2}$ and $s=\lceil\sqrt r\rceil$. Put $S=kB+A$ with $A=C+s-1$. The grid construction attains $S+1$ for $B\ge k$. The full rank grid and layer inequality already rule out a word capped by $S$ unless it contains a weakly monotone subsequence of at least $k+1$ positions. This is the reduction in [Defect.lean](Defect.lean).

## 2. Center the energy at the integer base

Set $E=\sum_i(w_i-B)^2$, $H=S^2-\sum_i w_i^2$. The weighted square inequality of Tidor, Wang and Yang ([Corollary 3.5](https://arxiv.org/abs/1608.04153)) gives the area estimate, with the tied case handled directly by the packing below. For $B\ge k^2$,
\[
 H+E=2B(kA-r)+A^2\le Bk^2(k-1)+3Bk^2.
\]
Both terms are nonnegative. A long chain has $k+1$ terms with aggregate shortfall at least $B-A$. Cauchy gives $B^2\le 8kE$ when $B\ge2A$. Using this alone loses a power of $k$. We need most of the leading term of the budget to go to $H$.

## 3. Reflect one coordinate

Use the longest increasing and decreasing predecessor weights as the coordinates of each square of side $w_i$, then reflect the increasing coordinate. Work with half-open integer intervals. With this orientation, on either kind of line, the tiles decrease strictly in side length as the coordinate increases. Indeed overlapping projections exclude the corresponding comparison. Tied piles are comparable both ways and must be separated on both axes. See [Slice.lean](Slice.lean), packing.

## 4. Recover the grid locally

A line has uncovered length $g=S-\sum w_i$ and variation $V=\sum|w_i-B|$, over the tiles it meets. Call it good if both are at most $T$, where $A\le T$ and $6T<B$. It meets exactly $k$ tiles because $|(n-k)B|\le A+g+V<B$. The tile of zero-based rank $i$ starts between $iB-T$ and $iB+2T$. Its width is at least $B-T$. Thus it covers the whole interval
\[
 I_i=[iB+2T,(i+1)B-2T).
\]
This recovers one common interval per rank without assuming the word has a full rank grid.

## 5. Compare two separated lines

For good parallel lines at distance at least $B+T$, corresponding tiles overlap in the orthogonal projection and are distinct. By the reflection rule their integer sides drop by at least one each. Consequently
\[
 g(y+B+T+d)\ge g(y)+k\qquad(d\ge0)
\]
when both lines are good. This is Piles.Slice.gap_step.

## 6. Count gap levels

For any set of $n$ good lines, each bin $[ik,(i+1)k)$ of gaps has at most $B+T$ members. Subtract the largest possible savings below a charge of $k^2$ per line. The total uncovered length is at least
\[
 k^2 n-(B+T)k(C+k).
\]
See [Count.lean](Count.lean). This estimate applies to an arbitrary subset of the lines.

## 7. Charge each empty point once

Adding the two directional estimates indiscriminately can charge the same hole twice. Restrict horizontal lines to good heights in $\bigcup I_i$. Every good vertical line is occupied at every such height by step 4. Hence its holes are disjoint from those already charged. This is Piles.Slice.joint in [Ledger.lean](Ledger.lean). For symmetry we can also restrict the second family to central coordinates.

## 8. Pay for exceptional lines

At the scales used here $4E<B^2$, hence $B/2\le w_i\le2B$. Each line meets at most $4k$ tiles. A bad line costs at least $T^2$ in $Tg+4k\sum(w_i-B)^2$ by Cauchy. On summing, each square occurs on exactly $w_i$ lines. Thus the number $R$ of bad lines in either direction satisfies
\[
 R T^2\le TH+8kBE.
\]
There are at least $k(B-4T)-R$ usable lines in each direction. Taking $B\le 2mT$, steps 6–8 give the book lemma [Piles.Slice.two_axis](Loss.lean):
\[
 Bk^2(k-1)T\le(T+2k^2)H+32k^3mE+10k^3T^2.
\]

## 9. Cancel the leading term

Choose $m\ge8$ with $k\le m^3$ and let $T=\lfloor B/m\rfloor$. When $B\ge4096 k^3m^2$ we have $T\ge64k^3m$. Subtract step 8 from step 2 multiplied by $T$. The $32k^3mE$ term can be absorbed, giving
\[
 E\le18Bk^2+20k^3T.
\]
The long-chain lower bound would imply $Bm\le144k^3m+160k^4$, impossible. Rounding $m$ up to the least allowed integer gives $m^3\le8k$ for $k\ge131$. See [Balance.lean](Balance.lean), [Power.lean](Power.lean) and [Eleven.lean](Eleven.lean).

## 10. A signed comparison across all slices (written continuation)

**Status.** This section gives a candidate strengthening to $O(k^{10/3})$. It has not been kernel checked. The new step is to show that large positive variation cannot be confined to a few regular lines.

Keep the assumptions of steps 1–3 and $B/2\le w_i\le2B$. First use a fixed coarse tolerance $U=\lfloor B/8\rfloor$ and call those good lines regular. Assume $B\ge16$ and $A\le U$. For a regular vertical line $x_0$, write its widths in rank order as $a_i$. Let
\[
 P=\sum_i(a_i-B)_+,\qquad J=\{i:a_i>B\},\qquad W=\bigcup_{i\in J} I_i(U),
 \qquad L=B-4U.
\]
Here $I_i(U)$ uses tolerance $U$ in step 4. Put $f=w_i-B$ on each square and zero on uncovered points. Let $D(x)=\sum_{y\in W} f(x,y)$.

For any other regular vertical line $x$ with widths $b_i$, the two vectors are ordered coordinatewise. At rank $i$ both tiles contain the same central height. They are either the same tile or strictly ordered in the direction of the sweep. Thus the total drop on $J$ is at most $g(x)$, since if the widths decrease the total drop is $g(x)-g(x_0)$. It follows that
\[
 D(x)=L\sum_{i\in J}(b_i-B)\ge LP-Lg(x).
\]

On any line let $v=\sum(w_i-B)^2$ over that line. Then $V^2\le4kv$. On an irregular line,
\[
 B^2+BV\ll Bg+kv.
\]
Indeed if $V>U$, use $U\ge B/16$ and $V^2\le4kv$. Otherwise $g>U$ and $V\le U$. Since $LP\le B^2$ and $|D(x)|\le 2BV$, the lower bound $D(x)\ge LP-O(Bg+kv)$ now holds on every vertical line. Summing gives
\[
 \sum_x D(x)\ge SLP-O(BH+kBE).
\]

In the other direction a regular horizontal line contributes exactly $B(A-g)+v$ to the sum of $f$, since it meets $k$ tiles. An irregular one contributes at most $2BV\ll Bg+kv$. Sum over the heights in $W$ to get
\[
 \sum_x D(x)\le SBA+O(BH+kBE).
\]
As $L\ge B/2$ and $S\ge kB$, comparison yields the uniform bound
\[
 P\ll A+H/(kB)+E/B\ll k^2+E/B.
\]
The same argument holds with the axes exchanged.

Take $R=\lceil k\sqrt B\rceil$. On every regular line with $g\le R$ we have $V=2P+g-A\ll R+k^2+E/B$. Choose a common integer tolerance $T$ of that order covering all these lines and at least $A$. In the regime $B\ge C_0 k^{10/3}$ for a sufficiently large absolute constant $C_0$, step 2 ensures $6T<B$. By step 8 at tolerance $U$ and the cost of lines with $g>R$, at most
\[
 O(H/B+kE/B+H/R)
\]
lines per direction need be omitted. Steps 6–7 then give
\[
 H\ge Bk^2(k-1)-O\!\left(k^3T+k^2(H/B+kE/B+H/R)\right).
\]
Since $H\ll Bk^3$, subtraction from step 2 yields
\[
 E\ll Bk^2+k^5+k^4\sqrt B+k^3E/B.
\]
The last term is absorbed for $B$ a sufficiently large multiple of $k^3$. The long-chain inequality gives $B^2\ll Bk^3+k^6+k^5\sqrt B$, forcing $B=O(k^{10/3})$. The remaining loss in this argument comes from balancing $k^3R$ against $k^2H/R$.

The mathematical development and Lean code were produced by OpenAI Codex under Sven Hardy Benson’s direction. The repository uses Lean as the release criterion. The formal endpoint of this branch is the exponent $11/3$. No historical priority or new real-valued constant is claimed.
