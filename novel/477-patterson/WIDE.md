# Crossing the doubling boundary on unequal tripods

For integers $2\le c\le b<a$ with $4c+30\le a\le 2b+1$,
[wideTripod](Wide.lean) gives a graceful labeling of the three-legged
spider with lengths $a,b,c$ placing zero at any specified vertex.
For example this covers $(2b+1,b,c)$ for every $b\ge 2c+15$.
The earlier [tripod](Tripod.lean) required $a+c\le 2b$ with a parity
restriction at equality. The two regions overlap and neither contains
the other. This is a family in [Patterson's Conjecture 5.4.4](https://cardinalscholar.bsu.edu/server/api/core/bitstreams/b44ff232-a480-4d64-aa44-8dff4535e28c/content#page=28).
The lower cutoff is sufficient. We claim neither optimality nor priority.

## The extra unit

A path of length $L$ has alternating labels $f(i)$ and $L-f(i)$
at even and odd positions. In the alpha construction the deficits
$f(i)$ are distinct on each parity and the consecutive sums run through
$0,\ldots,L-1$. To insert a third arm of length $b$, expand the high
labels by $b$. The old edges then carry the largest $L$ weights.
After complementing if needed, the first label of the new arm must
be the hub label plus $b$ and must lie in the vacant interval. The exact
test in tripodFit at hub position $c$ is

$$\lfloor (L-(c\bmod 2))/2\rfloor < f(c)+b.$$

For a target on the long arm, read from the shortest leaf, so $L=c+a$
and the target is at $j>c$. [pathBuffer](Buffer.lean) forces
$f(j)=0$ and $f(c)\ge\lfloor c/2\rfloor+1$ simultaneously.
Substitution gives the test even at $a=2b+1$.
For the hub itself these two requirements contradict each other.
For it and both shorter arms we instead span the shorter arms and
insert the longest, which has ample room.

## Why reverse twice?

For $j<2c+12$, start with a reversed Walecki path of length $u$
and append a path of length $j-1$ starting at $\lfloor u/2\rfloor$
before shifting its parity classes up by the splice rule. Reverse the
whole prefix. Position $j$ now reads the zero at $u$, while position
$c$ lies in the shifted part and gains at least $\lfloor(u+1)/2\rfloor$.
Choose $u$ between $c$ and $c+5$ (or one less if needed).
The two options $2v,2v+1$ preserve the inner starting value and
change the outer length by one, so at most one hits the forbidden
outer equality. Very close to the hub the odd option alone suffices.

Farther away, reverse a single block from the nearer end when possible.
At the central positions the seam can fail. There a path starting
at one built by repeatedly splicing reversed two-edge blocks satisfies
$f(i)\ge\lfloor i/2\rfloor-3$ throughout. This is enough after reversing
the prefix. The proof handles the long leaf separately by allowing
a freely chosen zero in a short prefix read from that end.

Run `./check.sh` in this directory for the pinned build and replay.
