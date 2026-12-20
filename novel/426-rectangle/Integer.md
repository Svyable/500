# Any proper subfamily, never the full rectangle

**Written proof.** The graph criterion below is formalized as
[DilationGrid.criterion](Rectangle.lean). The integer CRT and period
transport in this note have not been formalized in this generality.
The special integer example is [Grid.lean](../426-period-spectrum/Grid.lean).

## Statement

Suppose $m$ is the product of $r+s$ pairwise coprime integers greater
than one, divided into nonempty row and column blocks. Suppose
$m+1=QR$ with coprime factors $Q,R$ greater than one. Use $P=m(m+1)$.

There are $rs$ distinct integer tiles of size $m$ such that a subfamily
admits a common complement of least period $P$ exactly when it omits
some tile. Here $r,s$ always count the two blocks.

In particular, for $w=\omega(m)\ge 2$ and $\omega(m+1)\ge2$, taking the
prime-power factors in two balanced blocks gives a lower bound
$\lfloor w^2/4\rfloor$ on the unrestricted Helly number at this period.
This is an obstruction size, with no matching upper bound claimed.

The ratio to $w$ is unbounded. Take $m$ to be the square of the product
of any $w$ distinct odd primes. Then $m+1$ is twice an odd number greater
than one. No distribution theorem on primes is needed.

## Coordinates

By CRT identify the integers modulo $P$ with $(x,y,u,v)$, where $x,y$
are the vectors of row and column residues and $u,v$ are modulo $Q,R$.
Write $b(t)=[t\ne0]$. For cell $(i,j)$ choose one representative in
$[0,P)$ of every point

$$ (x,y,b(x_i),b(y_j)). $$

There are $m$ points and the tiles are distinct by varying a single
coordinate. A $P$-periodic complement on the integers is equivalent to
a subset of this group giving a unique representation. Indeed, for each
tile point there is exactly one possible integer remainder. Least period
$P$ says precisely that the subset has trivial translation stabilizer.

## Missing one cell

Omit $(a,b_0)$ and use the graph over all $u,v$ with $x_a=b(v)$,
$y_{b_0}=b(u)$ and other input coordinates zero. To cover $(X,Y,U,V)$,
the complement's two output coordinates must solve

$$ u=U-b(X_i-x_i(v)),\qquad v=V-b(Y_j-y_j(u)). $$

One right side is constant for every retained cell. This determines both
variables uniquely, then subtraction fixes the tile point.

If a translation preserves this graph, multiply it by $QR$ to see that
its horizontal component vanishes. Indeed the new translation is purely
horizontal, hence zero by graph uniqueness, and $QR$ is a unit modulo
$m$. Since the origin belongs and the only point with zero horizontal
component is the origin, the original translation is zero too.

## The full rectangle

Suppose a common complement exists. By
[the coprime dilation lemma](../426-period-spectrum/Dilation.lean),
multiplying the tile by any positive integer coprime to $m$ preserves
unique coverage with the same complement. Multiplying by $QR=m+1$
gives the whole horizontal subgroup. Thus the complement is a graph
$(X(u,v),Y(u,v),u,v)$.

Take two distinct graph points with differences $(x,y,d,e)$. For each
cell we must have

$$ (x_i=0\ \land\ d\ne0)\quad\text{or}\quad
   (y_j=0\ \land\ e\ne0). $$

Otherwise choose a positive multiplier congruent to $1,d,e$ modulo
$m,Q,R$, respectively. It sends the tile point over $(x,y)$ to the
given difference, contradicting uniqueness against the zero tile point.
If both horizontal vectors vanish, the displayed alternative already
holds. The multiplier needs to be a unit only modulo $m$.

Taking equal $v$ forces $X$ to depend only on $v$. Taking equal $u$
forces $Y$ to depend only on $u$. If both functions vary, choose two
$v$'s witnessing a change in some row and two $u$'s witnessing a change
in some column. The diagonal pair violates the displayed alternative
at their intersection. One function is therefore constant, and a unit
translation in the unused output direction preserves the graph.
This contradicts least period $P$.

The six-tile example uses rows 2,3 and columns 5,7,19 with outputs 13,307.
This argument concerns prescribed least periods. All tiles share the
ordinary complement $m\mathbb Z$. No T2 or historical priority claim.
