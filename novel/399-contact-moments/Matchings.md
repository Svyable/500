# Atlas 399 · Simultaneous matchings of equal hit sets

**The exact rate is open.** The new finite dichotomy and the reduction
below are unconditional. They do not use any lower-bound certificate.

Let $C\subseteq\{0,1,2\}^n$ be trifferent. Every triple of distinct
words takes all three symbols somewhere. Write $A(x,y)$ for the set of
coordinates where $x,y$ agree, and $H_q(x)=A(q,x)$ for the hits of $x$
on a mask $q$. A pair is in the middle interval when its Hamming distance
is strictly between $0.49n$ and $0.51n$.

## Finite dichotomy

[finite_dichotomy](Pinning.lean) proves that at least one of the following
holds for every such code.

1. $|C|<10^7(1.499985)^n$.
2. At least **99.997%** of the words $x$ have the following property.
   There are at least $1.404^n$ distinct partners $y$ in the middle
   interval. For each such pair, prescribe arbitrary ternary values on
   any at most $\lfloor n/12000\rfloor$ coordinates of $A(x,y)$.
   Some mask $q$ extends those values and has a matching covering
   **at least $1.219^n$ words**, including the edge $xy$. Every edge
   $uv$ in the matching is in the middle interval and satisfies

   $$H_q(u)=H_q(v),\qquad
     \{w\in C:H_q(w)\subseteq A(u,v)\}=\{u,v\}.$$

The matched-word count counts both endpoints. The mask may depend on
the pair and the prescription. The isolation test ranges over the
original code. The large prefactor in alternative 1 makes this an
asymptotic tool.

## How the extraction works

The [Agentic Information Theory project](https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html)
discusses the loss incurred by projecting onto hit sets for a single fixed
mask, including multiplicity at most two and minimality of doubled sets.
The starting point here is the [previous middle-distance estimate](TwoEnds.md)
built on [Bhandari–Khetan](https://arxiv.org/abs/2611.33212).
We retain the same pairs across many masks. No priority claim is made.

* [Isolate](Isolate.lean) proves that a pair has exactly $3^a$ compatible
  masks, where $a=|A(x,y)|$. Its mask is forced to the third symbol
  off $A(x,y)$ and is free on $A(x,y)$. Trifference forces every other
  word to hit this mask off $A(x,y)$. This gives the displayed isolation
  identity, uniqueness of mates, and disjoint Boolean intervals
  $[H_q(x),A(x,y)]$ for the different edges at one mask.
* [Premium](Premium.lean) divides each ordered middle pair's weight $2^a$
  uniformly across those masks. For a retained set $Q$ of masks, put
  $\epsilon=0.9999^n$ and let $f_Q(x,y)$ be the fraction of the pair's
  compatible masks in $Q$. Give the pair weight
  $g_Q(x,y)=2^a\max(0,f_Q(x,y)-1+\epsilon)$, and give all pairs outside
  the interval weight zero. Call positive-weight pairs live.
* [Network](Network.lean) maximizes, over $B\subseteq C$ and $Q$,

  $$\sum_{x,y\in B}g_Q(x,y)
       -|B|\epsilon\mu 2^n/50000-|Q|\epsilon\rho^{2n},\qquad
       \mu=|C|(2/3)^n,\quad \rho=0.99999.$$

  Removing a single word gives a lower bound on its live degree.
  Removing a single mask requires enough live pairs compatible with it.
  Restoring the discarded words and all masks bounds the middle pair
  mass of the discarded set. Applying [localization](Shell.lean) to
  that set shows that at least $0.99997|C|$ words remain whenever
  $\mu\ge10^7\rho^n$.
* [Branching](Branching.lean) converts both weighted lower bounds to
  cardinalities using the open interval for $a/n$. For each live pair
  the missing fraction of masks is less than $\epsilon$. An arbitrary
  prescription of $k$ coordinates on the agreement set occupies fraction
  $3^{-k}\ge\epsilon$ when $12000k\le n$. [Pinning](Pinning.lean)
  proves the extension and transfers the isolation statement back to $C$.

## The unrestricted rate

[rich_iff](Rich.lean) preserves every eventual exponential upper bound
with rational base at least $1.499985$, up to a constant factor.
[rich_strict](Rich.lean) proves the equivalence

$$\text{a base below }3/2\text{ works for all codes}\iff
  \text{a base below }3/2\text{ works for rich codes}.$$

A rich code has a common set $Q$ witnessing the two degree bounds
for **every** word and every retained mask. It also has the earlier
regularity conditions, including relative distance above 14% and
frequencies in $[1/82,1/80]$ for every four-coordinate pattern.
The proof first removes short pairs, performs the joint extraction,
then applies the earlier four-coordinate inversion at the first
length violating the proposed bound. The two sides of the equivalence
may use different bases if the proposed base is below $1.499985$.

## An independent counting test

For a mask $q$ and a set $I$ of erased coordinates, keep the words that
avoid $q$ outside $I$. Write $F$ for the number of pairs $(q,I)$ that
keep exactly two words. Mask values on erased coordinates still count,
so this convention assigns multiplicity $3^{|I|}$ to a partial mask.

[census_fifth](Faces.lean) and [face_bound](Faces.lean) give

$$2F\ge\sum_{x\ne y}5^{|A(x,y)|}
 \ge 1.5667^n(\mu-7\rho^n)\mu\,3^n.$$

The sum uses ordered pairs. Erase any subset of their agreement set
and forbid both words' symbols on the remaining coordinates.
There are two keeping choices and three erasing choices per agreement.
Every disagreement has one keeping choice. These partial masks isolate
the pair because every third word must separate it at a disagreement.
Other partial masks can also keep exactly two words.

In particular [sparse_improvement](Faces.lean) gives

$$ F/3^n<4(1.5666)^n\quad\Longrightarrow\quad
       |C|<8(1.499985)^n.$$

This leaves a specific gap. An upper bound on $F$ of the required
size for all large rich codes would suffice. The count above gives
the opposite direction. Neither regularity nor the matching property
has yet supplied that upper bound.

## A local obstruction and a counterexample

At a fixed mask draw an edge $ij$ if a word hits exactly $\{i,j\}$.
Mark it doubled if two distinct words realize it. [Cycles](Cycles.lean)
proves there are no triangles, and a four-cycle cannot have two
adjacent doubled edges. Along a path $a,b,c,d$ with the first two
edges doubled, the two words of the first edge must agree at $d$.
Closing the path forces them to differ there.

A five-cycle with all edges doubled **does exist**. The theorem
`TwoHit.sharp` checks ten words at length five. This precludes a
general bipartiteness argument for the doubled edges.
[Independent tests](replay.py) recount masks and erased sets on the
pentagon, the tetracode and a padded example. Run `bash check.sh`
for the full build, axiom audit and kernel replay.
