# Atlas 482 · Zaremba’s problem

[Multi-numerator descent](MENU.md) treats all bounded signed linear-fractional choices simultaneously.

[Exact worst digit under denominator descent](EXACT.md) gives the sharp bound for all multipliers and arbitrarily large witnesses.

**Complete formalization of [Nikita Shulga, *Radical bound for Zaremba’s conjecture*, Theorem 1.2](https://doi.org/10.1112/blms.13087).** The general bound-five conjecture remains open here.

## Asymmetric folds

[Proof guide and exact scope](ASYMMETRIC.md) · [Escape theorem](Escape.lean) · [Changing scale](Switch.lean)

The three-word construction escapes every finite menu of symmetric folds
in every progression containing an odd integer. A separate change of
scale gives two consecutive multiplier-seven joins at every Fibonacci
denominator $F_{6n+10}$.

## The third multiplier-seven step

[Sharp continuation theorem](THIRD.md) · [Lean statements](Sharp.lean)

For either orientation of the second word and every index, any third
multiplier-seven step with digit bound five must change the rescaled
numerator by **at least 218**. The first input attains 218. A third step
therefore exists even though retaining the entire previous convergent
is impossible. There are also exact third steps at the next two inputs.
The proof for the minimum ranges over the full infinite family.

## Exact target

For every integer $q\ge 2$ that is neither a power of two nor a power of three,
there exists an integer $1\le a<q$ with $\gcd(a,q)=1$ such that every partial
quotient of $a/q$ is at most $\prod_{p\mid q,\ p\text{ prime}} p - 1$.

[Zaremba.lean](Zaremba.lean) proves this as `ProofAtlas500.Zaremba.shulga`.
The list `quotients q a` uses ordinary successive divisions of q by a,
starting after the trivial initial zero and stopping at zero remainder.
The theorem `recover` proves that Euclid returns the supplied positive
word exactly when its last digit is at least two. This excludes spurious
bounds obtained by splitting the final digit.

[Audit.lean](Audit.lean) restates the result as
`ProofAtlas500.Audit.radical_exact`, quantifying over every iterate of
the Euclidean step. Its statement exposes the gcd and every quotient,
without relying on the list convention or a custom bound predicate.
The proof uses the main theorem. The audit file also checks the prime-power
conclusions in that form.

## Exponent-sensitive bound

Write $q=\prod_p p^{e_p}$. In column i of the binary exponents, put

$$
  z_i = \prod_p p^{\lfloor e_p/2^i\rfloor\bmod 2}.
$$

For **any** $k\ge3$, `binary_bound` gives a reduced numerator with all
digits at most k whenever every $z_i\le k+1$. For example, for
$q=2^1 3^2 5^4$ the nontrivial columns are 2, 3 and 5. This yields 4
in place of the radical estimate 29. The more general `column_bound`
allows any finite collection of positive bases, including composite ones.

The recurrence is $q_i=z_i q_{i+1}^2$. The proof starts at 1 and reads
the columns backwards. A stable word has length at least two, digits in
$[1,k]$, and both endpoints in $[2,k-1]$. For a prefix P with final
digit b appended, the fold with multiplier $z\ge2$ replaces that final
digit by $[b,z-1,1,b-1]$ followed by the reverse of P. At $z=1$ use
$[b+1,b-1]$ followed by the same reverse. The denominator identity and
preservation of stability are proved in Lean. A small exceptional set
covers starts that have no stable expansion. Four finite transition
tables for $k=3,4,5,6$ use kernel reduction. Larger k use explicit
words and congruences.

Each $z_i$ is bounded by the radical, so `radical_all` gives
$\max(3,\operatorname{rad}(q)-1)$ without exclusions. The lemma
`small_rad` handles the exact exceptions in Shulga’s theorem. In
particular `prime_powers` handles every positive power of every prime,
and `eleven_all` gives bound 10 for all positive powers of eleven.

## Bound five

The table in the Lean source contains 62 explicit words. Each is
checked for its digits, endpoints and denominator. The infinite step
uses the proved square fold. All exponents below are positive.

| Theorem | Denominator | Scope |
| --- | --- | --- |
| `two_three` | $2^a 3^b$ | Every such denominator at least 2 |
| `seven_towers` | $7^{c 2^j}$ | $1\le c\le68$, any $j\ge0$, equivalently odd part at most 67 |
| `eleven_towers` | $11^{c 2^j}$ | $1\le c\le56$, any $j\ge0$, equivalently odd part at most 55 |
| `mixed_towers` | $2^a 3^b p^{c 2^j}$ | Either range above, with $0\le a,b<2^j$ |

The [Math Discoveries results page, edition 6](https://mathdiscoveries.org/results/zaremba-powers-of-7)
lists exponent 47 as the first gap after accounting for the later
work on 43 and 45. The theorem `seven47` explicitly proves that

$$
\frac{1377185366348545616981663917583787856030}{7^{47}}
$$

is reduced and has 102 digits, each at most five. The first odd
exponents outside the two tables here are 69 for seven and 57 for
eleven. This is a statement about coverage in this directory only.
There is no priority claim.

To find seeds, fix some legal leading digits. If their two consecutive
continuants are Q and R, solve $Qx+Ry=q$ and vary the solution along
$(x,y)\mapsto(x-R,y+Q)$. Keep $0<y<x$ and run Euclid on $(x,y)$
to get the remaining digits. The search can skip intervals where one
quotient is already too large. Only the resulting digit strings enter
the proof. The independent [integer replay](replay.py) reconstitutes
the fractions, recomputes all quotients and tests two further folds per
seed. The earlier [auxiliary-pair work](https://github.com/Svyable/500/pull/3)
is separate. No results or code from that branch are prerequisites.

## Where the odd fold fails

For the multiplier 7, the required classical central digit is 6. For
11 it is 10. The first failed condition at bound five is $z-1\le5$.
The continuant equality itself survives.

The stronger theorem `center_capacity` applies to an arbitrary fixed
word C of positive digits at most five. Fix $p\ge7$ and a final digit b.
A denominator q is served if some prefix P with digits in $[1,5]$ gives

$$
  K(P,b)=q,\qquad K(P,C,\operatorname{reverse}(P))=p q^2.
$$

**At most two distinct denominators can be served by that pair (b,C).**
There is no length bound on C. Three distinct denominators would give
three distinct primitive slopes. Interpolation then forces the symmetric
part of the matrix of C. Its diagonal is $p b^2,p$ and its off-diagonal
entries sum to $2pb$. Unimodularity forces the entries $pb+1,pb-1$
in some order. In one orientation the second column is therefore
$(pb+1,p)$. Euclidean division would force a tail with ratio $p$,
where digits at most five allow at most six even with a terminal one.

The theorem `menu_capacity` adds these bounds. The theorem
`missed_odd_fold` shows that among the first $2m+1$ inputs $p^n$,
a menu of m pairs misses at least one. This rules out finite menus of
this symmetric form. It leaves open asymmetric constructions, centres
that vary without a finite bound on their number, and other algorithms.

## Minimax formulation

Write $D(q)$ for the least possible largest digit of a reduced fraction
$a/q$ with $0 < a < q$ for $q ≥ 2$. At 0 and 1 use the values in
[Formal Conjectures proposal 3838](https://github.com/google-deepmind/formal-conjectures/pull/3838).
Both values are zero. The proposal's five definitions are adapted under
Apache-2.0 from commit `30bf2ffa95ff14aa150db63902fc1d44bf479515`.
The [fork module](https://github.com/Svyable/formal-conjectures/blob/3a77a36c34bce548c354485868b9fbda0a620761/FormalConjecturesForMathlib/NumberTheory/Zaremba.lean)
and [FCBridge.lean](FCBridge.lean) contain identical proofs.

[Solution.lean](Solution.lean) proves eight results in this convention.
The comparison of quotient lists is by induction on Euclidean remainders.
The full list starts with a zero and its maximum agrees with the maximum
after deleting that zero. The empty minimization at denominator zero uses the default zero.

### A sharp infinite family

The family `Covered` consists of

$$
q = 2^a 3^b 5^d s^{2^j},\quad
0 ≤ a,b,d < 2^j,\quad s ∈ \{1\} ∪ \{7^c:1≤c≤68\} ∪ \{11^c:1≤c≤56\}.
$$

Each bit set in d must be clear in both a and b. A column therefore has
multiplier 1, 2, 3, 5 or 6. Starting at s, the square folds prove the
upper bound. This includes $150⋅11^{2^{j+2}}$ for every natural j.
The residues at 6 give $[0;6]$ and $[0;1,5]$, so $D(6)=5$.
The theorem `sharp_family` proves the supremum over this entire family
equals five. The theorem `remaining` gives an equivalence with the
unrestricted sharp claim after these denominators have been removed.

### Congruence versus size

[LocalLift.lean](LocalLift.lean) lifts any coprime pair $(q,a)$ modulo
any $m>0$ to a coprime pair $(Q,A)$ in the same two residue classes
with $Q≥N$ for any prescribed N. The fraction $A/Q$ has only digits 1
and 2 after the initial zero. A digit acts by $T_d(x,y)=(dx+y,x)$.
Modulo m the map is an injection on a finite set. Iteration implements
its inverse on each orbit. The identities
$T_0=T_1T_2^{-1}T_1$ and $T_{d+1}=T_2T_1^{-1}T_d$
simulate every Euclidean step. A periodic suffix of twos supplies
arbitrary height while preserving the residue and the canonical ending.
Apply this to $(0,1)$ modulo q to get arbitrarily large multiples of q
with digit bound two.

[Transfer.lean](Transfer.lean) controls the cost of dividing a denominator.
If $D(tq)≤k$ with $t≥1$ and $q≥2$, then

$$ D(q) ≤ t(k+2)-1. $$

For $Q=tq$ and a witnessing numerator A, the Euclidean remainders p,r
have coefficient magnitudes u,v with $Q=pv+ru$. The next coefficient
is $w=u+⌊p/r⌋v$. For any $0<y<Q$ choose the bracket $v≤y<w$.
If $Ay≡±e$ modulo Q with $e≥0$, the two adjacent congruences force
$e≥r$ by the best approximation argument in `best`. Thus
$Q < (k+2)ey$. Scaling both y and e by t gives the analogous inequality
for q and the numerator A modulo q with constant $t(k+2)$. Each
Euclidean quotient is strictly smaller than this constant.

Consequently `uniform_iff` proves that $\sup_q D(q)<∞$ is equivalent to
the existence of fixed C and k such that **every** $q≥2$ has a multiplier
$2≤t≤C$ with $D(tq)≤k$. The forward implication takes $t=2$.
The missing step for this approach is a uniform upper bound on t with
a fixed digit alphabet. The unconditional congruence theorem supplies
a lower bound on t of our choosing. It does not supply the required
upper bound. The sharp value five for all denominators remains outside
the scope of these proofs.

## Verification

Run `bash check.sh` with elan and Python 3. The project pins Lean 4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script
builds Solution and Sharp with warnings as errors, checks all 103 named axiom
reports against the standard three, replays sixteen modules with Lean's kernel,
and checks the seeds, joins, continuation bounds and both witness tables by
independent integer arithmetic.
Use `python3 replay.py 7 47` to display a sample certificate.
