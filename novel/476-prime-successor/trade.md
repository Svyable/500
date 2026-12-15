# A second proof by switching two colours

This proves the local identity in [Swap.md](Swap.md) directly with the
row-times-column sign used in Lean. It also gives a refinement in which
the locations of **all** other symbols outside the block are fixed.

Fix two rows $a,b$, two columns $i,j$ and distinct symbols $x,y,z$.
Use the following three patterns with these rows and columns in order.

$$
 I=\begin{pmatrix}x&y\\y&x\end{pmatrix},\qquad
 Q=\begin{pmatrix}x&y\\y&z\end{pmatrix},\qquad
 D=\begin{pmatrix}y&x\\z&y\end{pmatrix}.
$$

Write $[P]$ for the sum of the Latin signs of the squares exhibiting $P$.
We prove **$[I]=[Q]+[D]$ in every order**, even with any prescribed
locations of the symbols other than $x,z$ outside the block. In even
order, dropping the exterior prescription and swapping columns $i,j$
gives $[D]=[Q]$, which proves the required law.

## Involution

Make a bipartite graph of rows and columns. Draw just the edges coloured
$x$ or $z$ **outside** the marked block. The four marked vertices have
degree one and the others degree two. The component containing $b$ is
a path with another marked endpoint. At each interior vertex the colours
alternate. For the three patterns the exterior colours at the endpoints are

| Pattern | $a$ | $b$ | $i$ | $j$ |
|---|---|---|---|---|
| $I$ | $z$ | $z$ | $z$ | $z$ |
| $Q$ | $z$ | $x$ | $z$ | $x$ |
| $D$ | $z$ | $x$ | $x$ | $z$ |

The path has odd length if it ends in a column, so its end colours
coincide. If it ends in a row, its length is even and its end colours
differ. This gives exactly the following pairs of possible patterns.

| Other end | Exchange | Exterior operation | Ratio of Latin signs |
|---|---|---|---|
| $j$ | $I\leftrightarrow Q$ | interchange $x,z$ on the path | $+1$ |
| $i$ | $I\leftrightarrow D$ | interchange $x,z$ on the path | $+1$ |
| $a$ | $Q\leftrightarrow D$ | interchange $x,z$ off the path | $-1$ |

Perform the exterior operation and fill the block with the other pattern
in the indicated pair. At each unmarked vertex either both colours
switch or neither does. At the four marked vertices the table of exterior
colours gives exactly the colours needed by the new block. The result
is Latin. The underlying uncoloured exterior graph is unchanged, so the
same rule returns the original square.

## Sign check

Call a vertex switched if its incident exterior colours switch. At each
such vertex the permutation of its line undergoes one symbol transposition.
There is one further correction when $y$ changes diagonal. In each of
the two marked rows also swap the two marked columns, and in each of
the two marked columns also swap the two marked rows. These describe the
effect on the four separate line permutations and contribute four more
minus signs in total. Thus the ratio of signs is $(-1)^s$ for $s$ switched
vertices. For a column endpoint $s$ is the even number of vertices on
the path. For a row endpoint it is $2n$ minus the odd number of vertices
on the path.

Weight each square by its Latin sign times $+1$ on $I$ and $-1$ on
$Q,D$. Each matched pair then cancels. This proves the identity within
each fixed uncoloured exterior graph with the other entries held fixed.
The argument uses no nonvanishing assumption on any signed total.

The [test](check_intercalate.py) performs this operation starting from
every reduced square of orders four and six with first row marked, every
other row, each ascending column pair and every compatible choice of
the three colours. It recomputes row and column signs and applies the
operation again to the possibly **unreduced** output. At order six the
three rows of the operation table occur 103,680, 103,680 and 126,720
times, respectively. These are finite checks of the written proof.

## Implementation in Lean

[Switch.lean](Switch.lean) implements the same cancellation. To avoid a
recursion on paths, it allows additional two-colour cycles to switch.
Here is the correspondence between the two arguments.

1. The three patterns are named `A`, `B`, `C` in the order $I,Q,D$.
   Orient exterior $x$ edges from rows to columns and $z$ edges in the
   reverse direction. Every vertex has at most one predecessor, and two
   of $b,i,j$ have no predecessor. The vertices reachable from one of
   those sources are closed along edges in both directions and exclude
   the other source. Complement this set if necessary to keep $a$ out.
   Thus a union of components exists which omits $a$ and meets
   $\{b,i,j\}$. Choose any such union as a function of the uncoloured
   exterior graph alone. The choice is unchanged after the switch.
2. Write $R_r,C_c\in\{1,-1\}$ for the signs of the row and column
   switches, with $R_a=1$. For either $t=x$ or $t=z$, sum $R_r-C_c$
   and multiply $R_r C_c$ over the cells of colour $t$. The sum is
   $\sum_r R_r-\sum_c C_c$ and the product is $\prod_r R_r\prod_c C_c$,
   independently of $t$. Exterior cells contribute zero and one,
   respectively. Comparing the block contributions for $x,z$ gives
   exactly three possibilities for the switched marked vertices.
   They are $\{b,j\}$, $\{b,i\}$, and $\{i,j\}$, with respective
   products $+1,+1,-1$. They give the same three exchanges as in the table.
3. The row and column permutations are constructed separately, with the
   four extra swaps precisely when $i$ is switched. They agree in each
   cell, and applying them again restores the input square. Lean sums
   over the valid squares by this involution and uses the even-order
   column relabelling only at the last step.

[AllQuadratic.lean](AllQuadratic.lean) translates the result into the
local signed identity, derives the integer relation and applies it to
the online game. The determinant proof is independent of this code.
