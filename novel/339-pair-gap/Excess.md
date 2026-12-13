# Sharp excess, a forbidden pair, and descent

[Shadow.md](Shadow.md) gives the notation. Take $r=k+2$, $|T|=3r-1$,
and put $L=\binom{3r-1}{r-1}$ and $g=\binom{3r-3}{r-2}$. The proposed
sharp estimate is $|A|\le 2|Z|+g$ for every closed tail $A$. This
estimate remains open. The following equivalences and descent are
checked in Lean.

## Two equivalent statements

1. **Arbitrary tails.** Define $D(A)$ to consist of the $(r-1)$-sets
   $u$ outside $Z$ for which every one-point extension in $T$ belongs
   to $A$. Then $|A|+2|D(A)|\le 2L+g$ for every $A$.
2. **A forbidden pair.** On $T\cup\{x,y\}$, every family of $r$-sets
   with no three disjoint members and no member containing both $x,y$
   has size at most $2L+g$.

Each statement separately is equivalent to sharp excess.
See [sharp_iff_live and sharp_iff_avoid](Excess.lean). The forbidden
pair bound is attained by taking the two-star on two points of $T$
and deleting the edges containing both $x,y$.

The key is to let the bound for a fixed tail vary with that tail.
Permit $2L+g+|W(A)|$ edges, where $W(A)$ consists of the available
double cores. Enlarging the tail can only shrink $W(A)$. Thus the
compression argument for a maximal violating tail still works. The
hypothesis of `MaxTail` now compares only extensions containing the
old tail, precisely the comparisons used by `force`. This gives
`sharp_iff_charge`. To apply it to a family avoiding the pair, add
all available doubles. A new matching would require two disjoint
tail members avoiding their core. In the other direction, both
single extensions of every member of $D(A)$ can coexist with $A$.
No two such cores conflict, since the one remaining point would
extend one core to a tail edge witnessing that the other was blocked.

## Descent through every ground-set size

[Descent.lean](Descent.lean) proves the following implication with
no smaller-rank bounds assumed. If there is a counterexample on $V$
in rank $r$ with $|V|\ge3r+1$, there is a rank $s$ with $2\le s\le r$,
a set $T\subseteq V$ of size $3s-1$, and a closed tail $A$ on $T$
simultaneously satisfying
$$
|Z|\ge\binom{3s-3}{s-1},\qquad
|\partial Z|\ge\binom{3s-3}{s-2},\qquad
|A|>2|Z|+|\partial Z|.
$$
In particular it must also beat sharp excess. This is `descent`.
The theorem `all_of_excess` takes only the proposed excess estimates
through rank $r$ as input.

For a ground set larger than the base size, maximize the number
of edges avoiding one vertex. Its deletion and its link are both
matching-free. Indeed, if three link cores are disjoint, two spare
points can replace the vertex on two cores by maximality, leaving it
on the third. Pascal's identity then gives the induction step.
At the base size apply the exact shadow equivalence. If either
lower-rank bound fails, descend again on $T$. If both hold, apply
them to the safe cores in ranks $s-1$ and $s-2$ on this same $T$.
Ranks zero and one are proved directly.

## Seven distinguished vertices (integer computation)

The independent [replay](replay_excess.py) checks statement 1 for
every shifted family determined solely by its intersection with
the first seven vertices, for all $r\ge4$. This calculation and the
polynomial argument below are separate from the Lean declarations.

For $r\ge7$, write $m=3r-8$ for the number of ordinary vertices.
A rule is a collection of traces on the seven distinguished vertices.
Shifting requires the collection to be upward closed under adding a
bit and replacing a bit by an earlier bit. These operations suffice.
The recursion processes masks in decreasing order, always permitting
exclusion, and permitting inclusion exactly when every required
predecessor has been included. There are 44,315 rules.

A core with trace $u$ has at least one ordinary point outside it.
Consequently all its extensions are selected iff the rule accepts
$u$. It is blocked iff the complement of $u$ among the seven points
splits into two accepted traces. The ordinary points left outside
the core fill the two complementary sets to rank $r$ exactly.
This includes the split into two empty traces when $u$ is full.
Terms for unrealizable cores have zero multiplicity.

Each accepted trace of size $h$ contributes one to $c_h$. If it is
also unblocked, add two to $c_{h+1}$. Thus the score is
$\sum_{j=0}^8 c_j\binom{3r-8}{r-j}$. Subtract this score from the
two-star score, then multiply by the positive factor
$\prod_{i=1}^8(2r-8+i)/\binom{3r-8}r$. Each binomial becomes
$$
\prod_{i=0}^{j-1}(r-i)\prod_{i=j+1}^8(2r-8+i).
$$
The gap is now a polynomial of degree at most eight. For each of
5,779 distinct coefficient vectors the replay checks all nine
forward differences at rank seven, starting with order zero.
All are nonnegative. Newton's formula expresses the gap at $7+n$
as their sum weighted by $\binom nj$, proving the sign for every
integer $n\ge0$. Only one rule has the two-star coefficient vector.

For ranks four through six, discard traces larger than the rank
before testing complementary splits. Every upward shifted rule on
the realizable traces extends to one on all traces by including all
larger sets. Direct evaluation gives the following results.

| Rank | Distinct rules | Maximum |
|---:|---:|---:|
| 4 | 23,809 | 366 |
| 5 | 43,142 | 2,222 |
| 6 | 44,314 | 13,741 |

Nothing here requires a general extremizer to have only seven
distinguished vertices. Extending the count beyond this restriction
is unresolved.
