# Atlas 213 · Exact Zarankiewicz numbers with complementary row sets

Write $z(m,n;s,t)$ for the largest number of ones in an $m$ by $n$
binary matrix having no all-ones $s$ by $t$ submatrix. The first
forbidden dimension counts rows. Repeated columns are allowed.

## Exact intervals for arbitrary complements

Let $c$ be the number of omitted rows, $1\le c<m$, and write $d=m-c$.
The forbidden rectangle has $d$ rows and $b+1$ columns. Put
$L=b\binom mc$ and write $z=dn+g$. All parameters are nonnegative
integers. [Pack.lean](Pack.lean) defines `Exact m n (c-1) b z`
as an upper bound and an attaining binary matrix.

* **Every capacity**. For $n\ge L$, $g=L-n$ by `beyond`.
* **Divisible capacity**. If $b=ca$, then from $a\binom m{c-1}\le n\le L$
  the answer is $g=\lfloor(L-n)/d\rfloor$ by [General.lean](General.lean).
* **Three omitted rows, $m\ge6$, $b=3a+2$**. Set
  $P=a\binom m2+\lfloor m^2/4\rfloor$. On $P\le n\le L$,
  [Frontier.lean](Frontier.lean) proves
  $g=\min(P,\lfloor(L-n)/d\rfloor)$. A balanced cut supplies the bonus
  pairs. The upper bound allows signed deviations from the uniform
  multiplicity and charges columns with zero or one missing row.
* **All residues, including four omitted rows**. For $b=ca+r$, put
  $H=\binom m{c-1}$ and $P=aH+r\lceil H/m\rceil$.
  [Colors.lean](Colors.lean) proves $g=\lfloor(L-n)/d\rfloor$ on
  $\max(P,L-d(P+1)+1)\le n\le L$. Color each $(c-1)$-set by the sum of
  its row labels modulo $m$. Two subsets obtained by deleting different
  rows from the same $c$-set have distinct colors. Repeat a largest
  color class $r$ times, thinning it to the required size first.

[Layers.lean](Layers.lean) counts each column once for every $c$-set
containing its zero set. This gives $dg+n\le L$. Given a packing of
$P$ columns with $c-1$ zeros, retain exactly $\lfloor(L-n)/d\rfloor$
of them in the stated range. Each remaining unit of local capacity
accepts a column with exactly $c$ zeros. The strict inequality
$L<d(P+1)+n$ takes advantage of integer rounding.

### Four omitted rows on ten points

For $b=4a+r$ replace $P=120a+12r$ by $120a+13r$ in the last interval.
[Ten.lean](Ten.lean) supplies 13 triples, using four disjoint perfect
matchings on six points. Each row lies in at most four bonus triples
when each four-set can contain at most one. Hence $3|D|\le40$ and the
packing is optimal for this restriction.

For $b=5$ the certified interval begins at 247 instead of 253.
At 247 columns the construction uses 133 triples and 114 four-sets,
giving $133\cdot7+114\cdot6=1615$ ones. At 246 columns the same upper
bound would require a gain of 134. The packing limit rules out adding
14 bonus triples to the full uniform layer. It leaves open whether
other columns or changes to that layer can attain the bound.

## Three omitted rows with capacity $3a+1$

For integers $m\ge 6$ and $a\ge 0$, put

$$
C=a\binom m2,\qquad B=C+\lfloor m/2\rfloor,\qquad L=(3a+1)\binom m3.
$$

For **every** $n\ge\max(3,C)$, [Solution.lean](Solution.lean) proves

$$
z(m,n;m-3,3a+2)=(m-3)n+
\begin{cases}
C+3 & n<C+3,\\
\min\{n,B,\lfloor (L-n)/(m-3)\rfloor\} & C+3\le n\le L,\\
L-n & n>L.
\end{cases}
$$

The theorem `zarankiewicz` proves the upper bound and produces a matrix
attaining it. The statement quantifies over actual columns indexed by
$\mathrm{Fin}(n)$. The theorem `diagonal` takes $m=3a+5$ and $a\ge1$.
This gives forbidden $K_{t,t}$ for every $t=5,8,11,14,\ldots$ on parts
of sizes $t+3$ and $n$ in the specified range.

| Forbidden rectangle | Rows | Columns | Maximum ones |
|---|---:|---:|---:|
| 5 by 5 | 8 | 28 | 171 |
| 5 by 5 | 8 | 32 | 192 |
| 5 by 5 | 8 | 64 | 352 |
| 5 by 5 | 8 | 65 | 356 |
| 8 by 8 | 11 | 110 | 993 |
| 8 by 8 | 11 | 128 | **1139** |
| 8 by 8 | 11 | 235 | 1995 |
| 8 by 8 | 11 | 236 | 2002 |

For $B\le n$ and $(m-2)n\le L$, the aggregate incidence budget permits
all $n$ columns to have two zeros. The theorem `loss` shows the exact
shortfall from $(m-2)n$ is $n-B$. For example, in the 11 by 128 case
each such column uses 9 slots, so 1152 slots would fit in the budget
of 1155. The exact maximum is 13 ones below 1152. The theorem
`eight_by_eight` states this extremum directly with natural numbers.

## Upper bound

Encode each column by its zero set $e$. For every triple $T$, at most
$3a+1$ columns have $e\subseteq T$. Define the gain $G$ over $(m-3)n$
by giving each column weight $3-|e|$. Summing over triples shows
$(m-3)G+n\le L$ and $G+n\le L$. These are the ordinary incidence
bounds. The extra constraints are

$$
G\le B,\qquad G\le\max(n,C+3).
$$

Here is the integer argument.

1. Assign each row pair its multiplicity minus $a$. Each all-ones
   column also adds one to every pair of a fixed maximum matching.
   This costs at most one at any triple and pays at least three in total.
   Let $v_i$ count columns with only row $i$ zero.
2. Add $\lfloor(v_i+v_j)/2\rfloor$ to pair $ij$. Now every triangle
   has signed weight at most one. A triangle meeting both parity classes
   has weight at most zero. [Triangle.lean](Triangle.lean) shows total
   pair weight at most $\lfloor m/2\rfloor$, and at most zero when
   both classes occur. To see the mechanism, delete the endpoints of
   a positive pair. At most one unit is removed, less one for every
   mixed triangle through that pair. When the surviving cut becomes
   constant, every triangle through the pair was mixed.
3. Write $v_i=2q_i+r_i$ with $r_i\in\{0,1\}$. The added sum equals
   $(m-1)\sum q_i+\binom{\sum r_i}{2}$. Its shortfall from $2\sum v_i$
   is at most three. In the constant-parity case with a positive
   charge it also pays for the matching allowance within the same
   three-unit error. [Charge.lean](Charge.lean) and [Upper.lean](Upper.lean)
   combine these estimates. If there are no singleton zero sets or empty
   zero sets, each column contributes at most one to the gain.

## Constructions

* At the first three widths take $a$ copies of every pair, remove
  the three pairs on three selected rows and insert the three singleton
  zero sets there. This gives $C$ columns and gain $C+3$. The selected
  triple and a disjoint triple each accept one more column of gain zero.
* For the middle range take $a$ copies of every pair and one extra copy
  of each pair of a maximum matching. Thin this to the prescribed gain
  $p$. Exactly $L-(m-2)p$ slots remain. Put $n-p$ triple columns in these
  slots. A triple column uses only its own slot.
* Beyond $L$, saturate every triple and use any fixed four-element zero
  set for the remaining columns.

[Matrix.lean](Matrix.lean) converts the multiplicities to and from
labelled columns. [Boundary.lean](Boundary.lean), [Build.lean](Build.lean)
and [Tail.lean](Tail.lean) prove the three constructions.

## Scope and prior work

[ProofAtlas #213](https://www.proofatlas.ai/open-problems/) asks for the
asymptotic order with a fixed forbidden $K_{t,t}$ and a growing total
vertex count. The exact family here has one part fixed for each $t$.
It leaves the general asymptotic problem unresolved.

The classical incidence argument is part of the Roman bound framework.
Related work includes [Chen, Horsley and Mammoliti](https://doi.org/10.1002/jgt.23068)
on unbalanced numbers with two forbidden rows, and
[Davies, Gill and Horsley](https://doi.org/10.1016/j.disc.2025.114924)
on improved upper bounds for general parameters. The pair argument is
related to the [extremal multigraph literature](https://web.mat.bham.ac.uk/A.Treglown/multigraphaccepted.pdf).
The separate [Quantavane row](https://quantavane.com/exact-values/)
for eight rows concerns a forbidden 4 by 4 rectangle. The eight-row
diagonal case here forbids 5 by 5. These comparisons do not establish
priority for this formula or for any particular numerical entry.

## Reproduce

With elan and Python 3, run `bash check.sh`. This pins Lean 4.36.0 and
Mathlib, compiles with warnings as errors, replays all modules in
the Lean kernel and checks the named axiom reports. The offline
option expects Lean on PATH and the dependency directories in LEAN_PATH.

Run `python3 witness.py 11 128 2` to print an example matrix. This
separate Python check counts the common columns for every prohibited
row set. The Lean proof has no dependency on the script.
