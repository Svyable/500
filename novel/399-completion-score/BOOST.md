# Improving the Wallis coefficient by 25/24

For every integer $m\ge1$, the construction gives

$$T(4m)\ge \frac{25}{24}\sqrt{\frac{\pi}{2}}\,(9/5)^m.$$

For $m\ge2$ the stronger finite estimate is

$$(25^m+4-3\cdot9^m)T(4m)^2\ge (25/24)^2(\pi/2)81^m.$$

The [previous ceiling](WALLIS.md) holds for its original degree formula. We change that formula at degree two and propagate the gain. The exponential base stays fixed. This leaves T(10) open and makes no claim of priority.

## The deletion argument

Let $v,e,p$ count vertices, edges and degree-two vertices of a finite 3-uniform hypergraph of maximum degree two. Write $B(p)=1$ if $3\nmid p$ and zero otherwise. We find an independent set of size $r$ satisfying

$$9r+9e\ge9v+2p+B(p).$$

When $p=0$, deleting one vertex per edge suffices. Otherwise remove a degree-two vertex and both incident edges. The available budget for the decrease in $2p+B(p)$ is nine. At most five degree-two vertices disappear from the count, including the chosen vertex.

* If $3\mid p$, a loss of five creates a bonus of one, so even this case costs only nine.
* Otherwise some edge mixes degrees one and two. Indeed, if every edge meeting the degree-two vertices lay entirely among them, counting incidences would give $3\mid 2p$. Choose a degree-two vertex on a mixed edge. The degree-one neighbor limits the loss to four, so the cost including any lost bonus is at most nine.

The bound without the bonus assigns weights $1,2/3,5/9$ to degrees zero through two. The old degree-two weight was $8/15$.

## Propagation

Let $f$ be the [original weight](Uniform.lean). Set $g=f$ below degree two and $g=(25/24)f$ thereafter. Its successive drops are nonincreasing. For maximum degree $D\ge3$, removing a maximum-degree vertex reduces other degrees by $2D$ in total. Each unit gains at least $g(D-1)-g(D)$, and the recurrence gives $2D(g(D-1)-g(D))=g(D)$. Induction therefore yields an independent set of size at least $\sum_x g(d_x)$.

[Rescue.lean](Rescue.lean) applies a supporting line at the integer mean-degree bound $d=(25^m+2-3\cdot9^m)/2$ for bad triples on the $9^m$ words. This gives $9^m g(d)$ for $m\ge2$. [Boost.lean](Boost.lean) applies Wallis, handles $m=1$ directly and proves the squared coefficient is optimal for this new unrounded formula. This last statement places no upper bound on the extremal code size.
