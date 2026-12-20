# Three sets of six integers with pairwise but no joint least-period tiling

**Theorem (Lean).** There are three six-element subsets of the integers such
that every pair has a common tiling complement of least positive period
30,030, yet no complement of that least period works for all three.

| Tile | Elements |
| --- | --- |
| A | 10296, 19305, 26026, 35035, 46046, 55055 |
| B | 2730, 15015, 22750, 35035, 42770, 55055 |
| D | 2310, 17325, 20020, 35035, 40040, 55055 |

Each tile represents every class modulo six once. All three therefore
tile with $6\mathbb Z$, whose least positive period is six. The distinction
between a period and the least period is essential.

This gives $H(6)\ge 3>\omega(6)$ for the Helly question about arbitrary
integer tiles at a prescribed least period. It improves the tile cardinality
of [the size-3990 counterexample](https://github.com/Svyable/500/pull/169).
Six is the first size with two different prime factors. For prime-power
sizes the [anchor theorem](../426-period-spectrum/Anchor.lean) already
rules out this pairwise phenomenon. A singleton forces the complement
to be all of $\mathbb Z$.

## How the obstruction works

Write a residue as $6n+15015i+20020j$ modulo $30030$. The labels $i,j$
record its residues modulo 2 and 3. The remaining coordinate $n$ runs
modulo $5005=5\cdot7\cdot11\cdot13$. For $a,b$ take the six points
with $n=a[i=0]+b[j=0]$. The respective parameters are $(1001,715)$,
$(455,0)$ and $(0,385)$.

A common complement of the proposed least period has exactly one pair of
labels $(p(n),q(n))$ above each $n$. Tile D forces parity agreement at
fixed $n$ by comparing the two unshifted ternary labels 1 and 2. The same
labels force ternary agreement once parity agrees. If the fiber is empty,
covering targets with ternary labels 0 and 1 would force two different
labels above $n-385$.

The same collision test gives periods 1001 and 455 for $p$, and 385 for $q$.
The first tile adds a dichotomy.

* If $p(n+715)=p(n)$, then $q(n+715)=q(n)$.
* Otherwise $q(n+715)=q(n+1001)=q(n-1001)$. The parity change persists
  under translation by 1001. Thus $q$ is constant along the five-point
  orbit there, since twice the step still generates that orbit.

Consequently 715 is always a period of $q$. If it is also a period of $p$,
the complement has period 4290. Otherwise transport a parity change to
any point using $1=1001+715+3\cdot455-8\cdot385$. The first and third
terms preserve $p$, while the others preserve $q$. This forces 2002 to be
a period of both labels, giving period 12012. Neither is divisible by
30030.

## Witnesses for the pairs

Write $x,y,z,w$ for the residues of $n$ modulo $5,7,11,13$.
The table gives the conditions for a label to equal one. Otherwise it is zero.

| Pair | $p$ | $q$ |
| --- | --- | --- |
| A, B | $w=y=0$ | $w\ne0,\ x=z=0$ |
| A, D | $z=y=w=0$ | $z\ne0,\ x=0$ |
| B, D | $w=0$ | $x=y=z=0$ |

For each tile one can determine one label first, then the other.
The lemma **triangular** proves existence and uniqueness by this procedure.
A period $s$ makes $6s$ a period, so translation by $s$ preserves both
label functions on the fibers. Their supports force $5005\mid s$.
The original period then preserves both residue labels, forcing $6\mid s$.

## Verification and scope

Run **bash check.sh** here with Lean 4.36.0 and bubblewrap. The script
checks all residues independently for the positive witnesses, compiles
Solution.lean with warnings fatal, audits **Six.counterexample**, replays
it with leanchecker and compares it with Challenge.lean.in. The statement
template uses the standard empty proof for Comparator. The proof imports
only Init and uses no search certificate. The challenge quantifies over
arbitrary subsets of the integers and requires the whole period subgroup
to be exactly $30030\mathbb Z$.

This is a related question to Coven–Meyerowitz T2. It neither disproves T2
nor changes the prior proof attribution in [the T2 adapter](../426-coven-meyerowitz/).
AI-assisted work for Svyable. No historical priority or registration claim.
