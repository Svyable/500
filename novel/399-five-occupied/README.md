# Atlas 399 · Exactly five occupied parallel planes

**Computer-assisted theorem.** The maximum size of a trifferent code in
$\mathbb F_3^{11}$ meeting exactly five cosets of a common two-dimensional
subspace is **34**. Thus every code of size at least 35 supported on at
most five such cosets is a subset of the four-plane normal form.

Two additional conclusions hold without any restriction on total support.

* If two parallel planes are full, the two smallest occupancies among
  any three further occupied cosets of that direction sum to at most 9.
* A trifferent code sharing at least 33 words with a full trifferent
  four-plane union has size at most 34 if it contains any outside word.
  The bound is attained.

We use the [density theorem](../399-plane-density/README.md) and the
[unique extension and normal form](../399-unique-extension/README.md).
The argument and two new finite checks below are outside the Lean kernel.
This result leaves the unrestricted maximum $T(11)$ open.

## Proof of the upper bound

Trifference means that each triple of distinct words displays all three
symbols in some coordinate. By deletion it suffices to exclude size 35
with all five cosets occupied. Write their occupancies in decreasing order
$a\ge b\ge c\ge d\ge e\ge1$, each at most 9.

If $2c+e>18$, then $c\ge7$, and density completes both the first three
planes with the fourth and the first three with the fifth. This violates
unique extension. Hence $2c+e\le18$.

**Small fifth coset.** If $e\le2$, then $c+d\ge15$ and $c\ge8$.
Thus $2c+d>18$, and the first four planes complete by density.
Their full union $K$ is the four-plane normal form up to isometry. The
code retains at least 33 words of $K$ and uses an outside word. The
deletion check below rules out size 35.

**Larger fifth coset.** If $e\ge3$, then $c\le7$. Thus
$b+d+e=35-a-c\ge19$. Also $d\ge5$, since otherwise
$a+b+c+d+e\le18+7+4+4=33$. The two-anchor check below rules out
$b+d+e>18$ and $d\ge5$ together.

For a code of size at least 35 on at most four cosets, all four
occupancies are at least 8. Density completes these planes, which proves
the asserted classification.

## Two anchors

More generally, take any five occupied parallel cosets with decreasing
counts $a,b,c,d,e$. Suppose $b+d+e>18$. Use the first two as anchors
$V,X$. For each of the remaining three cosets $Y$, the union of the
three full planes $V,X,Y$ is trifferent by density, since
$2b+e\ge b+d+e>18$. For any two remaining cosets $Y,Z$, every triple
using one word in each of $V,Y,Z$ separates, and likewise with $X$ in
place of $V$. Indeed the three occupancies sum to more than 18, so the
missing words eliminate fewer than nine of the nine common translations
by the direction. A bad triple would translate to a retained bad triple.

[five.cpp](five.cpp) checks that under these conditions no two of the
three remaining cosets can both retain five words. Consequently
$d\le4$. With $a=b=9$, if $d+e>9$ then $d\ge5$, a contradiction.

The exhaustive check uses the 38 direction shapes and normalized indices
of the [previous census](../399-unique-extension/README.md). Translate
$V$ to the origin. The four nonzero coordinate forms are $x,y,x+y,x-y$
with nonincreasing multiplicities, followed by zero forms. Each coset
representative has a zero in the first $x$ and first $y$ positions.

1. Enumerate each possible $X$ for which $V\cup X$ is trifferent.
   Sort the digits of its representative within each block. The two
   prescribed zeros remain zero. Scale nonzero digits on zero-form
   coordinates to 1 before sorting. These operations preserve $V$.
   Every anchor pair therefore has a representative in the search.
2. Enumerate **all** cosets $Y$ completing $V,X$ to a trifferent
   triple of full planes. Make them vertices. Join $Y,Z$ when the
   two mixed triple tests above pass. Each test translates its first
   point to zero and compares all 81 choices of the other two.
3. For every triangle, test each of its three pairs of planes separately.
   For the pair $Y,Z$, subtract the representative of $Y$. For every
   five-element mask in $Y$, mark the slots in $Z$ that fail with some
   two elements of that mask. Reverse the planes for a second table,
   replacing the offset by its negative. A pair of masks survives exactly
   when each avoids the other's forbidden slots. This checks all
   $\binom95^2=15{,}876$ choices. Results are cached by offset difference
   within each direction shape.

The check counts 3,574 normalized anchor choices, 217,460 vertices,
490,992 edges and 310,269 triangles. No tested pair admits two compatible
five-element masks.

## Deletion cost and sharpness

[stability.cpp](stability.cpp) uses the four offsets of the normal form.
For each of the $3^{11}-36=177{,}111$ outside words $u$, build a graph
on $K$ with an edge $vw$ whenever $u,v,w$ fail to separate. The deleted
words of $K$ must cover this graph. Branch on the two endpoints of any
uncovered edge, with a budget of three deletions. Every cover of size at
most three contains a terminal selection from this recursion.

No cover uses fewer than three vertices. Exactly 72 outside words admit
a cover of size three. Their 72 deletion sets are all distinct, and the
checker rejects a deletion set shared by different outside words. Thus
with at least 33 words of $K$ retained, an outside word forces exactly 33
retained words and is the only possible addition.

For equality, use the four coset offsets in the order
$00000000000$, $02200211000$, $02120001010$, $00220212221$,
adding $(x,x,x,x,y,y,y,x+y,x+y,x-y,x-y)$ modulo three.
Delete the zero-parameter words in the first and second cosets and the
$(1,0)$ word in the fourth. Add $00000210000$. The checker verifies
34 distinct words, occupancies $(9,8,8,8,1)$, and all 5,984 triples.

## Reproduction

Run `bash check.sh` with a C++17 compiler for both new checks. The
checks have no data dependencies. To replay the earlier results used in
the proof, run `bash ../399-unique-extension/check.sh` separately.
