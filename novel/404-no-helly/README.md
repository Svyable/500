# There is no finite Helly number even for six-point tiles

The period varies with the family. All tiles have exactly six elements.

For every $k\ge1$ there are $k+2$ sets of six integers and a positive integer $P$
such that every proper subfamily has a common tiling complement of least
period $P$, but the full family has none. All members tile with $6\mathbb Z$.

## Construction

Choose $k$ pairwise coprime moduli $r_j>1$, each coprime to 2310.
For example, take $r_j=1+2310\prod_{i<j}r_i$.
Let $P=6\cdot5\cdot7\cdot11\prod_j r_j$. By the Chinese remainder
theorem write a residue as $(i,j;u)$ with $i$ binary, $j$ ternary and
$u=(x,y,w,z_1,\ldots,z_k)$ of respective moduli $5,7,11,r_1,\ldots,r_k$.
Let $e_v$ be the unit vector on axis $v$. Use any integer representatives
of each of the following six-point sets, with $i,j$ ranging independently.

$$
\begin{aligned}
A &= \{(i,j;[i=0]e_x+[j=0]e_y)\},\\
D &= \{(i,j;[j=0]e_w)\},\\
B_h &= \{(i,j;[i=0]e_{z_h})\}\quad(1\le h\le k).
\end{aligned}
$$

Any set of residues lifts periodically to the integers. For our tiles,
exact tiling with this lift is equivalent to unique sums in the finite
group, since each tile projects injectively. Least period $P$ is equivalent
to trivial translation stabilizer there.

## Every deletion works

Use a complement of the form $\{(p(u),q(u);u)\}$ with labels in $\{0,1\}$.
Write $Z=0$ when all $z_i=0$, and $Z_{-h}=0$ when all except $z_h$ vanish.
These are the conditions for a label to be one.

| Omitted | $p$ | $q$ |
| --- | --- | --- |
| $A$ | $w=0$ | $x=0,\ Z=0$ |
| $D$ | $w=0,\ y=0$ | $w\ne0,\ x=0,\ Z=0$ |
| $B_h$ | $z_h=0,\ y=w=0$ | $z_h\ne0,\ x=0,\ Z_{-h}=0$ |

For each retained $B_i$, $p$ ignores $z_i$, so a target determines the
binary tile label, then the base point and ternary label. For retained $D$,
$q$ ignores $w$ and one starts with the ternary label. For retained $A$,
the omitted tile's special coordinate ($w$ or $z_h$) is unchanged. When it
is zero, $q=0$ and one solves first for $j$, then $i$ since $p$ ignores $x$.
Otherwise $p=0$ and the reverse order works since $q$ ignores $y$.

A stabilizing translation has zero binary and ternary components. Indeed,
raising it to the order of the base group kills its base component and
acts invertibly on the two label groups. A graph admits no nonzero
label-only translation. The support of $p$ now forces zero translation
on all axes it tests. The support of $q$ forces zero translation on each
remaining axis. This proves triviality of the stabilizer.

## No joint complement

Suppose there were a common complement in the finite group with trivial
stabilizer. It must be a graph. Two points with the same base would
collide using $D$ since the unshifted labels form
$\mathbb Z_2\times\{1,2\}$ and their differences exhaust the label group.
Counting gives exactly one point at every base.

For $B_i$ any change of $p$ across a $z_i$ step produces a collision,
using the shifted binary label on the starting side and the other on the
ending side. Ternary labels are free. Likewise $D$ forces $q$ independent
of $w$, because $0-1,0-2$ realize both nonzero ternary differences.
For $A$ the binary argument still works across $x$ since unshifted ternary
labels 1 and 2 realize every difference. Hence $p$ depends only on $(y,w)$.

Fix $w,Z$. Between adjacent $y$ rows where $p$ agrees, $q$ agrees at each
$x$, using equal nonzero tile binary labels and the shifted versus unshifted
ternary labels in $A$. Where $p$ changes, the same test with opposite
binary labels forces

$$
q(x,y+1)=q(x+1,y)=q(x-1,y)
$$

for every $x$. Translation by two generates $\mathbb Z_5$, so both rows
are constant in $x$ with the same value. Thus $q$ always ignores $y$.

If $p$ ignores $y$ as well, translation along $y$ stabilizes the graph.
Otherwise choose a changing pair of rows at some $w$. The equality above
holds for every $Z$. Since $q$ ignores $y,w$, it ignores $x$ everywhere.
Then translation along $x$ stabilizes the graph. Both alternatives
contradict the required least period.

This argument concerns the least period of one shared complement.
It is consistent with the existence of a common ordinary periodic tiling.

## How to read the formalization

**Unbounded.unbounded** starts with a natural number $n$. It uses $k=n+1$
and produces $n+3$ indexed sets, an explicit positive period and a witness
for every single deletion. Repeating a tile would make that deletion
ineffective, so the sets are distinct. A smaller subfamily lies in a single
deletion and can use its witness. This proves unboundedness at size six.

The proof works directly over the signed integers. It uses $R=\prod r_j$,
$N=385R$ and $P=6N$. Since $R\equiv1\bmod 2310$, $N\equiv1\bmod6$.
The point $6t+3Ni+4Nj$ has residues $i,j$ modulo 2 and 3 and base coordinate
$t$ modulo $N$ after division by six in the base group. The nonzero shifts
used for $x,y,w,z_i$ are $N/5,N/7,N/11,N/r_i$ respectively. Each generates
the individual cyclic factor, so these are unit-vector steps after a change
of generator.

* **build** appends a fresh factor $1+2310R$. It tracks both divisibility
  for the positive examples and a linear combination proving that the
  binary shifts together generate the step 77.
* **incompatible** proves the orbit argument over the integers. The binary
  label has period 77. The ternary label has period $5R$. The identity
  $77(3+6900G)-46(5R)=1$, where $R=1+2310G$, propagates a change of the
  binary label to the whole base.
* **triangular** solves the two residue equations in the appropriate order.
  **Split.least** proves exactness of the period by two coprime moduli.
  **omitCross**, **omitP** and **omitQ** instantiate the three deletion cases.

This strengthens the [three-tile example](https://github.com/Svyable/500/pull/255)
and [the obstruction at size 3990](https://github.com/Svyable/500/pull/169).
The shifted-tile bound in [#162](https://github.com/Svyable/500/pull/162)
uses a restricted class. The result here concerns arbitrary integer tiles
and an exact prescribed least period. It makes no new claim for the
Coven–Meyerowitz T2 theorem.

## Which smaller periods survive?

The same families satisfy a stronger uniform statement: any common complement with period $P$ also has period $P/7$ or $P/5$. Both shorter periods are attained as exact least periods, by two different common complements. Thus they are precisely the two maximal least periods under divisibility among common complements with period $P$. The binary and ternary labels force the split. If the binary label is unchanged by a step of $55R$, both labels have that period. Otherwise one binary change forces ternary periodicity at $154R$; combining it with $5R$ gives $77R$, a period of the binary label as well. Here $P=6\cdot385R$.

## Verification

Run **bash check.sh** in this directory with Lean 4.36.0 and bubblewrap.
The solution imports only Init. The script checks the construction's
arithmetic independently for sizes 3 through 11, compiles the proof with
warnings fatal, checks the endpoint's axiom list, runs leanchecker and
compares the solution against the separate statement template using
Lean, NanoDa and con-ron. The theorem itself uses no computed examples.
The template contains the statement hole required by Comparator.

AI-assisted work for Svyable. No claim of registration or historical priority.
