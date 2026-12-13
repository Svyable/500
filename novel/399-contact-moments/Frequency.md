# Atlas 399 · How often can a matching recur?

**Exponential size alone is compatible with exact four-coordinate
uniformity, large minimum distance and adversarial pinning.** The
numerical requirements of [the near-Elias reduction](Matchings.md)
remain open. The results below concern different regimes of the same
ternary trifference problem. No priority claim is made.

For a mask $q$, define $H_q(x)=\{i:x_i=q_i\}$. A pair $x,y$ is
compatible if $H_q(x)=H_q(y)$. The mask is forced to the third symbol
wherever the two words differ. A middle pair has distance strictly
between $0.49n$ and $0.51n$. Compatibility of distinct words at a fixed
mask gives a matching by [matched](Isolate.lean).

## A counterexample to the qualitative obstruction

[Linear.coexistence](Coexistence.lean) proves the following for **every**
integer $t\ge40000$ at length $n=8400t$. There are ternary linear spaces
$H\subset B$ of respective sizes $3^t,9^t$ with all of these properties.

* $B$ is trifferent. Every pattern on every four distinct coordinates
  occurs exactly $|B|/81$ times. Every distinct pair has distance
  strictly between $0.48n$ and $0.70n$.
* Use the same graph at all masks. Join $x,y$ if $0\ne y-x\in H$.
  Every word has $3^t-1$ partners, all middle pairs.
* Every codeword $c\in B$ is a mask matching at least $3^t-1$
  endpoints in this graph. These $9^t$ matchings are pairwise edge-disjoint.
  In fact no pair from $B$ can be compatible with two different masks in $B$.
* For every edge $xy$, prescribe any mask values on any set $I$ of at
  most $\lfloor n/12000\rfloor$ agreement coordinates. A compatible
  mask realizing the prescription matches at least $3^{t-|I|}-1$
  endpoints, including $x,y$. All such witnesses belong to one
  family of masks with at least $3^{t-\lfloor7t/10\rfloor}-1$
  matched endpoints per mask.
* Nevertheless, for **each** middle pair $x,y$ of $B$, among all its
  compatible masks, the fraction supporting even one other middle edge
  of $B$ is at most $3^{-752t}$. This last count allows other edges
  outside the designated graph. In particular $B$ fails `Rich`.

The construction has code size $(9^{1/8400})^n$. This is a test of
which hypotheses matter. It gives no improvement on the best known
lower base. The unrestricted problem and the bounds of
[Bhandari–Khetan](https://arxiv.org/abs/2611.33212) are discussed in
[TwoEnds.md](TwoEnds.md). For background on linear trifference see
[Bishnoi, D'haeseleer, Gijswijt and Potukuchi](https://arxiv.org/abs/2301.09457).

### Why the construction works

1. [Generators](Generators.lean) constructs a space of size $3^t$ at
   length $6300t$ in which the zero fraction of each nonzero word is
   strictly between $0.32$ and $104/300$. For a fixed word $a$ and
   length $300k$, count the possible new generators $v$ using
   $\sum_v u^{\#\{i:a_i+v_i=0\}}=(u+2)^{300k}$.
   Tilts $0.94,1.06$ bound the rejected proportion by $2(0.89)^k$.
   A union bound covers all old $a$. Negation handles the other coset.
   [Padding](Padding.lean) appends $2100t$ zeros, so every nonzero
   direction in the padded space $H$ has middle weight.
2. Grow $H$ by $t$ more generators in the full length. At each step at
   most $1/162$ of all choices are forbidden by the new coset weights.
   Each missing pattern on four fixed coordinates appears in exactly
   $1/81$ of all generators. Averaging over the allowed choices gives
   one that fills at least $1/162$ of the current missing patterns.
   [Strength](Strength.lean) proves
   $81(8400t)^4(161/162)^t<1$. Surjectivity and translation give exact
   equal frequencies. All nonzero weights lie in $(0.48n,0.70n)$.
3. If a triple $x,y,z$ misses every rainbow, then
   $d(x,y)+d(x,z)+d(y,z)=2d(x,y+z-x)$ by checking one coordinate.
   The left side exceeds $1.44n$ and the right side is at most
   $1.40n$, since $y+z-x\in B$. This proves trifference in
   [Linear](Linear.lean).
4. At the center $c=-(x+y)$, reflect $c+g$ to $c-g$ for each
   nonzero $g\in H$. Changing the mask on $I$ leaves all reflections
   with $g|_I=0$ intact. The kernel has size at least $3^{t-|I|}$.
   Two compatible codeword masks would have a difference supported
   outside the support of $x-y$, violating trifference with zero.
   See [Reflections](Reflections.lean).
5. [Overlap](Overlap.lean) proves the rarity assertion. Suppose two
   different middle edges $xy,uv$ share a mask. Put $d=x-y$, $g=u-v$
   and $r=|\mathrm{supp}(g)\setminus\mathrm{supp}(d)|$.
   Trifference of $u,v,x$ forces $r>0$, so $d+g,d-g$ are nonzero.
   Counting at each coordinate gives
   $$
   |d+g|+|d-g|+|g|=2|d|+3r
   $$
   where bars denote Hamming weight. In particular $r>0.09n$.
   The new edge forces $r$ additional mask letters. For a fixed
   first pair, a union bound over $|B|^2=3^{4t}$ ordered pairs
   costs at most $3^{4t-756t}$ of its compatible masks.

## What the near-Elias hypothesis forces instead

A live edge in [Rich](Rich.lean) requires a common mask family occupying
**more than** $1-0.9999^n$ of that edge's compatible masks. The partner
and matched-endpoint bases are $1.404$ and $1.219$, respectively.
Both bases are much larger than those in the construction.

[mobile_strict](Rotation.lean) proves that a strict exponential upper
improvement for unrestricted codes is equivalent to one for `Mobile`
codes. [mobile_iff](Rotation.lean) preserves each rational upper base
at least $1.499985$ up to the leading constant. A trifferent rich code
with $|B|\ge10^6(1.499985)^n$ is mobile.

For every such code the following conclusions hold with a single
choice of the retained mask family guaranteed by `Flex`.

* Fix **any** word $x$, a list of at most $1.0009^n$ other words of the
  code, and a list of at most $1.0107^n$ arbitrary masks. At least
  $6(1.404)^n$ live partners $y$ are more than $0.51n$ away from every
  listed word. For each of these partners one may still prescribe any
  values on any $I\subseteq A(x,y)$ with $12000(|I|+1)\le n$.
  Some retained compatible mask realizes them, matches at least
  $1.219^n$ endpoints and agrees with every listed mask in strictly
  fewer than $0.49n$ positions. It shares **no middle edge** with any
  listed mask, even outside the live graph. See `extension` and
  `Unused.disjoint`.
* For $n\ge12000$, at **each** $x$ there are more than $1.0107^n$
  masks matching $x$, with pairwise agreement below $0.49n$ and hence
  pairwise edge-disjoint middle matchings. These families may depend
  on $x$. Each four-coordinate pattern has at least $|B|/82$ such
  starting words. See `fan`, `Fan.no_repeat` and `pattern_fans`.

### Two quantitative overlap bounds

[Tilt](Tilt.lean) uses $\sum_{y\in B}\prod_i w_i(y_i)\le2$ for
arbitrary weights in $[0,1]$ summing to two at each position. Choose
the excluded letter with probabilities $1-w_i(a)$ independently.
Every resulting box contains at most two codewords.

For a fixed root $x$ give each middle partner $y$ weight $2^{-d(x,y)}$
and spread this weight uniformly over its compatible masks. All the
following bounds are on unnormalized mass.

* [MaskTail](MaskTail.lean) bounds the mass with at least $0.49n$
  agreements with any fixed old mask by $2(1.0109)^{-n}$. Give each
  agreement a factor $4/3$. When the root letter differs from the
  old mask letter, the three local weighted sums, after dividing by
  two, are $10/9,1/2,2/3$. They are dominated by $41/36$ times a
  fractional box. When the letters coincide the sums are
  $10/9,1/2,1/2$, also dominated at that price. The product estimate
  and the threshold give the asserted tail.
* [Rival](Rival.lean) bounds the mass with
  $d(u,y)\le d(x,y)+d(x,u)/7$ by $2(1.001)^{-n}$ whenever
  $d(x,u)>0.14n$. On disagreements of $x,u$ use the weights
  $0.883,0.602,0.515$ for the root, rival and third letters. On
  agreements use $1,1/2,1/2$. This gives the gain
  $1.03^{d(x,u)}(7/6)^{d(x,y)-d(u,y)}$ over the original weight.
* [Fresh](Fresh.lean) sums the two costs. The mask list is charged
  against an additional $0.9999^n$ fraction of each live pair's
  compatible masks. The remaining slack pays for arbitrary pinning.

These results leave a quantitative gap. Edge-disjoint matchings can
still share vertices. The estimates do not force the total number
of distinct edges to exceed the available pairs. Proving that the
required sizes **and** near-total coverage cannot persist at the
Elias scale remains open.
