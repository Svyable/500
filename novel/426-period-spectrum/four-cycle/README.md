# Four maximal compatible groups at size fourteen

The bound in [the fixed-shift classification](../UniversalPatterns.lean)
fails for general integer tiles at exactly the same least period.
With $m=14$ and $P=210$, take the four sets

$$
A_{u,s}=\{15i+s\,\mathbf 1_{u\mid i}:0\le i<14\},
\qquad u\in\{2,7\},\quad s\in\{70,42\}.
$$

Every set represents all residues modulo 14 exactly once. They therefore
share the complement $14\mathbb Z$. Requiring the complement to have
**least** period 210 leaves exactly four maximal families. Pick one tile
at shift 70 and one at shift 42, independently. This exceeds $\omega(14)=2$.

## Why the same shift fails

For $x$ in any common complement, cover $x+s+15$ with the label-7 tile.
A shifted index $i=0$ or $7$ puts $x+15-15i$ in the complement. Then
unshifted indices 2 and $i+1$ collide at $x+30$. An unshifted index gives
$x+s-15j$ in the complement, with $j=i-1$ between 0 and 12. For each label
$u$, if $u\nmid j$, tile points $s$ and $15j$ collide at $x+s$. Hence both
2 and 7 divide $j$, so $j=0$. Translation by $s$ preserves membership
forwards. Iteration gives the converse under period 210 since $s$ divides
210. This contradicts minimality.

## Why distinct shifts work

For labels $a,b$ at shifts 70 and 42 respectively, take the integers
$x\equiv f(x)\pmod {14}$. If $a=b$, let $f$ be zero at multiples of 15 and
$a$ elsewhere. Otherwise take

$$
f(x)=a\,\mathbf 1_{3\nmid x}+b\,\mathbf 1_{5\nmid x}.
$$

Shifting by 70 preserves $f$ modulo $a$, and shifting by 42 preserves
$f$ modulo $b$. Thus to cover $t$, first test $u\mid t-f(t)$ to determine
the shift, then recover the unique index modulo 14. If $t$ is a period,
both $15t$ and $t$ belong to the complement since it contains zero.
The first forces $14\mid t$ and the second then forces $15\mid t$.
The independent Python check uses the equivalent single-marker construction
with the nonzero value at multiples of 15 for equal labels.

## Verification and scope

Run `bash check.sh` with Lean 4.36.0. [Four.lean](Four.lean) imports only
Lean core. It expresses integer sets as predicates, cardinality 14 via a
bijection from Fin 14, and the least period via the full subgroup of periods.
The theorem `distinct` proves all tiles distinct, `pattern` treats every
subfamily, `four` enumerates the maximal families bijectively, and
`counterexample` rules out injecting them into the prime divisors of 14.
The two-tile obstructions here do not violate a Helly bound. See the
[separate grid example](../Grid.lean) for that question.

## Priority check

[Sands (2004)](https://doi.org/10.1016/j.jalgebra.2003.08.021) applies to
individual cyclic factorizations of sizes 14 and 15. The tile side here
has period $15u$ modulo 210. [Łaba and Zakharov (2025)](https://doi.org/10.1112/blms.70023)
study minimal periods, and [Hu, Wang, Wang and Zhu (2026)](https://arxiv.org/abs/2611.22849)
treat prime-power tile cardinality. A search for simultaneous complements,
prescribed least periods and maximal compatible families found no match for
this four-cycle statement. This is a counterexample to extending the
repository's bound. No claim of historical priority or smallest size is made.
