# A one-fifth bound for the two largest pivot deficits

**Lean theorem and written proof.** The accompanying `Fifth.lean` proves `CaseA.Model.deficit_fifth` over the imported `New617.Deficit` module. This strengthens the two-row estimate in [Sneiderman’s 20,000 argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-20000/Argument.md). At order $r \ge 10{,}000$, the two largest shortfalls $m,n$ satisfy
$$
m+n>r/5.
$$
The normalized budget outside these two rows is therefore strictly less than $4/5$. This lemma supplies a starting budget for the rank tests. It does not alone give a cutoff of 10,000.

## Inputs

Work in a graph $G$ on $r^2+1$ vertices with an independent set $P$ of $r$ pivots. Both cliques and independent sets have size at most $r$. The support of a vertex consists of the pivots in its closed neighborhood. Each vertex has one or two supports and at most $r$ vertices have two. Also assume the number of unordered nonedges induced on any set $S$ satisfies

$$
e(S)\ge(r-1)(|S|-r).
$$

These are precisely the [pivot assumptions](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-2980000/Cutoff298/Supports.lean) and the [missing-pair floor](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-20000/New617/DeficitGap.lean) used in the prior proof. For a coloring with no required witness, the pivot theorem supplies such a target color, and the floor follows by deleting an endpoint of each edge in each other color separately.

Write $C_i$ for the vertices supported only by pivot $i$. Each $C_i$ is a clique, since two nonadjacent members could replace one pivot. Put $d_i=r-|C_i|$. The sum of the $d_i$ is the number of two-support vertices minus one. Designate a largest row deficit $m$, and let $n$ be the largest of the other deficits. Ties are allowed. We use the previously proved $m>r/9$ from [DeficitLinear.lean](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-20000/New617/DeficitLinear.lean), the lemmas `linear` and `ninth`.

Suppose towards a contradiction that $m+n\le r/5$. The arithmetic below uses an integer $p>0$ with $p^2>r+mn$, an upper bound $A$ for the number of assigned outsiders in any row, and a smaller upper bound $F$ on that number outside the designated row.

## Assignment and marks

For clarity we recall the [assignment lemma](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-20000/New617/DeficitAssign.lean). A hole for $v$ in a set is a member outside its closed neighborhood. We may partition all vertices into parts $B_i\supseteq C_i$ so that each vertex of $B_i$ has at most $p$ holes in $C_i$. Write
$$
H_i=\left\lfloor (r-d_i+p-1)/2\right\rfloor,
\qquad M_i=\{v\notin B_i: v\text{ has at most }H_i\text{ holes in }C_i\}.
$$
Every nonedge inside any $B_i$ has at least one endpoint in $\bigcup_j M_j$.

Here is a direct verification. Between $C_i$ and $C_j$ there are at most $r+d_id_j$ edges, by subtracting the floor on their union from $|C_i||C_j|$. Hence lists of at least $p$ vertices each, in two distinct rows, admit a nonadjacent pair. Assign each singleton to its own row. For any remaining vertex, if both its support rows had at least $p$ holes, the vertex and a nonadjacent pair of holes could replace its two pivots. Assign it to a support row with fewer than $p$ holes.

For a nonedge in $B_i$, suppose neither endpoint is marked anywhere. In each other row they have at least $2(H_j+1)-|C_j|\ge p$ common holes. Their supports include $i$ and at most two further pivots. Choose one common hole in each of the further support rows, nonadjacent when there are two. The endpoints and these holes can replace the union of the supports, increasing the independent set. This proves the marking assertion.

## Counting assigned outsiders

For one row abbreviate $x=|B_i\setminus C_i|$, $d=d_i$, $b=|M_i|$, $H=H_i$. Then
$$
(r-1)(x-d)\le e(B_i)\le px+x^2/2.
\tag{1}
$$
In fact the last term can be $x(x-1)/2$ in place of $x^2/2$. If
$$
2(r-1)(J+1-d)>(2p+J)(J+1),
\tag{2}
$$
we have $x\le J$, by using $C_i$ and any $J+1$ assigned outsiders in (1) with that sharper term. We check (2) for $A$ in every row and for $F$ outside the designated row.

Here is a lower bound that complements the upper caps. Let $X$ be the number of assigned outsiders in the designated row. The other $r-1$ parts have total size $r(r-1)+1+m-X$, and at most $r-X$ outsiders since all outsiders have two supports. Summing (1) on just those parts gives
$$
(r-1)(m-X+1)\le(p+F/2)(r-X).
\tag{3}
$$

## Only count as many marks as needed

Set $Q=p+A$. For each row let
$$
L=2(r-1-H-x-Q)+1,\qquad b'=\min(b,L).
$$
The arithmetic ensures $L>0$. In `Fifth.lean` we use the slightly smaller nonnegative threshold $r+d-(3p+2A+2x+2)$ directly. The argument below also works at this threshold, even if it is zero. Choose any $b'$ of the marks in $M_i$ and adjoin them to $B_i$. The floor on this union, less the at most $(H+x)b'+b'(b'-1)/2$ possible missing pairs meeting the new vertices, gives
$$
e(B_i)\ge (r-1)(x-d)+Q b'.
\tag{4}
$$
This holds even when $b'=0$.

If $b>L$, use $2H\le r-d+p-1$ to get
$$
L\ge r-2-3p-2A+d-2x.
$$
Combining (1) and (4) then gives
$$
(r-1)d\ge Q(r-2-3p-2A+d)+(r-1-3p-2A)x-x^2/2.
\tag{5}
$$
The arithmetic below contradicts (5). Thus no row is truncated. This is where the argument avoids a quadratic bound on the total number of marks and uses (3) instead.

Now $b'=b$ for every row. Summing (4) gives at least $r-1+Q\sum_i |M_i|$ missing pairs within parts. But each vertex has at most $p+A=Q$ holes in its assigned part. Since each such pair has a marked endpoint, there are at most $Q\sum_i|M_i|$ pairs. This contradiction finishes the argument.

## Exact numerical checks

Run `python3 check_pair.py`. Its sixteen rows $(l,u,w,a,b)$, expressed in units of $1/10000$, cover the interval $[1/9,1/5]$ for $m/r$. In this paragraph $b$ denotes a cap parameter. Choose a row with $l\le m/r\le u$, and set
$$
\epsilon=1/10000,\quad h=1/5-l,\quad
p=\lceil wr\rceil,\quad A=\lfloor ar\rfloor,\quad F=\lfloor br\rfloor,\quad v=w+\epsilon.
$$
We have $n/r\le h$, $1/r\le\epsilon$, $p/r\le v$. The check $w^2>\epsilon+u h$ suffices for the rectangle test. The checks
$$
2(1-\epsilon)(y-z)>(2v+y)(y+\epsilon)
\quad\text{for }(y,z)=(a,u),(b,h)
$$
suffice for (2) because $(\lfloor yr\rfloor+1)/r>y$.

Put
$$
c=1-2\epsilon-3v-2a,\quad q=w+a-\epsilon,\quad
t=\frac{v+b/2}{1-\epsilon},\quad X_0=\max(0,(l-t)/(1-t)).
$$
The checks give $0<q<1$, $0<t<1$, $0\le X_0\le a$, $c\ge a$, $c+l\ge 2a$, $c\ge 2b$. In particular $L/r\ge c+d/r-2x/r\ge0$, and $L$ is odd. By (3), $m/r-X/r\le t(1-X/r)$, so $X/r\ge X_0$.

With $z=d/r$ and $y=x/r$, (5) would imply
$$
z\ge q(c+z)+cy-y^2/2.
$$
Here $Q/r\ge q$, and the right-hand side is increasing in $y$ for $0\le y\le a$. The excess of the right-hand side over $z$ decreases with $z$. For the designated row the check $q(c+u)+cX_0-X_0^2/2>u$ rules it out. For all other rows the check $q(c+h)>h$ rules it out, even at $x=0$ or $d=0$. All the comparisons use rational arithmetic. The Lean checks round $X_0$ down to a multiple of one millionth and verify the last strict inequality even at that smaller value.
