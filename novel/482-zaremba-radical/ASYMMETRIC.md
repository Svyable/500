# Asymmetric folding at digit bound five

## Results

Write $D(q)$ for the minimum, over coprime $0<a<q$, of the largest partial
quotient of $a/q$. Each result below is proved for the canonical expansion
with the leading zero omitted and the last quotient at least two.

* [Escape.lean](Escape.lean), `escape`. Fix **any finite menu** of symmetric
  centers, any positive modulus $m$, any odd residue representative $r$,
  and any threshold $N$. There is a $q≥\max(N,2)$ congruent to $r$ modulo
  $m$ such that, with $q_0=q$ and $q_{i+1}=3q_i^2$, we have

  $$D(p q_i^2)≤5 \qquad (i≥0,\ p∈\{3,5,7,9,11,13\}).$$

  At every level and for each of $p=7,9,11,13$, every legal template
  on the given menu fails for that same input. In particular, the
  construction can avoid all the templates simultaneously.
* [Escape.lean](Escape.lean), `continuation_iff`. For the direct join of
  a linked triple across a digit $d∈\{1,2,3,4,5\}$, the right-column link
  to a new scale-two auxiliary with **any positive odd coefficient** can
  be retained exactly when $d=1$. This is an obstruction for that
  particular output coordinate and scale.
* [Switch.lean](Switch.lean), `double_seven` and `switch_family`.
  For every $n≥0$, take $q=F_{6n+10}$ with $F_0=0,F_1=1$.
  Two consecutive joins at scales 2 and 4 give $D(7q^2)≤5$ and
  $D(343q^4)≤5$. The second word has stable outer digits. Consequently

  $$D\!\left(2^a 3^b (343 F_{6n+10}^4)^{2^j}\right)≤5
  \qquad (j≥0,\ 0≤a,b<2^j).$$

The congruence result gives arbitrarily large representatives of a
prescribed residue class. It does not prescribe their exact size. The
Fibonacci construction proves two successive odd steps. Iteration of
arbitrarily many odd steps starting from powers of seven remains unresolved
here, as does the unrestricted bound-five conjecture. No priority claim is made.

[The third step](THIRD.md) gives a uniform lower bound on the necessary
change of numerator, proves sharpness and verifies three individual
third steps.

## The invariant

For a word $W$ multiply the matrices $T_d=\begin{pmatrix}d&1\\1&0\end{pmatrix}$
in word order. The result has rows $(q,r)$ and $(a,s)$, so its fraction
is $a/q$. Reversal transposes this matrix. In a linked triple $A,B,C$
the denominators are $q,2q,q$, respectively. Write $(q,r)$ for the
first row of A, $(2q,R)$ and $(b,t)$ for the rows of B, and $c$ for
the numerator of C. The two links are

$$2r+R=q,\qquad b+2c=q.$$

One seed is $A=[4,3]$, $B=[5,5]$, $C=[3,4]$ at $q=13$.
The denominator of $A[d]B^{\rm rev}$ is $(dq+r)2q+qR=(2d+1)q^2$.
This proves the cases through 11. Splitting both terminal digits into
$[e-1,1]$ and using central digit 5 gives 13.

[Asymmetric.lean](Asymmetric.lean) proves the following replacement.

1. Form the new A by the join across 1.
2. Use the two terminal expansions of C on opposite sides of 5, reversing
   the right word. Orient them so the left determinant agrees with B.
   This gives the new B.
3. Decrease the last digits of B and A by one. Join the shortened B
   to the reversed shortened A across 2 to form the new C.

The two determinant corrections cancel, preserving both links at $3q^2$.
The resulting inputs satisfy $3q_i=(3q)^{2^i}$. A fixed symmetric
template requires the same prefix on both sides. The new construction
uses two different denominators on the two sides.

## Why every odd residue is reachable

[Residues.lean](Residues.lean) inserts synchronized blocks into the
three words. Starting at the seed above, prepend to their **interiors**
one row of the table at a time.

| Move | A | B | C |
|---|---|---|---|
| X | 4 | 4 | 4 |
| Y | 5,1,3 | 3,1,5 | 4,2,2 |
| D | 3,1,5,4 | 4,2,2,4 | 4,5,1,3 |

The proof checks the links by tracking column relations. Modulo any
positive integer the three first-component actions are permutations.
One can implement their inverses by forward iteration on finite orbits.
Their product $X^{-1}YD^{-1}XYD^{-1}XX$ sends $(x,y)$ to $(x,y+24x)$.
Twelve paths reach all odd classes of $4x+y$ modulo 24 with $x=±1$.
The shear handles all remaining multiples of 24. Enlarging the modulus
forces the lower bound on the integer representative. Finally,
`menu_capacity` bounds the set of hits of a finite menu for a fixed
large multiplier. Choose the threshold beyond all four such sets.

## Why changing scale works twice

The new right entry after joining A and reversed B across $d$ is
$r'=(dq+r)b+qt$. Its determinant relation is $2r'=pqb±1$ for
$p=2d+1$. If the next auxiliary of denominator $2pq^2$ had right
entry $x$ with $2r'+x=(2j+1)pq^2$, then $x=2pq(jq+c)±1$.
The signed residue at coefficient $q$ has size $q$.
The bound-five Euclidean gap inequality would give $2pq^2<7q^2$.
This is impossible for $p≥5$. The general scale version is `no_relink`.

For the change of scale, let $P=[4,4]^n$ and $T=[3,1,2,1]^n$, with
word powers denoting repeated concatenation. Use the following words.

| Word | Digits | Denominator |
|---|---|---|
| A | $P[4,4,3]$ | $q$ |
| B | $[5]P[4,5]$ | $2q$ |
| S | $A[3]B$ | $7q^2$ |
| V | $[1,1]T[3,1,2,1,2,4,4,1,2,1]T[4,2]$ | $4(7q^2)$ |
| Output | $S[1]V$ | $7(7q^2)^2$ |

Here B and V are already in the order used on the right. The two
repeated blocks have trace 18 and determinant one. A common recurrence
for their matrix entries proves these identities at every index.
For $n=0$ the primary denominators are $55$, $21{,}175$, and
$3{,}138{,}664{,}375$.

## Reproduction

Run `bash check.sh`. The four new modules are part of the default build.
The script checks the named axiom reports and replays every module with
the Lean kernel. The separate `python3 replay_asymmetric.py` check runs
integer Euclid on 363 triple states and 128 changes of scale, including
a wrong-center negative control. The Lean proofs use no Python output.
