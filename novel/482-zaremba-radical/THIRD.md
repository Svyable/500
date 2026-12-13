# When a third fold must change the numerator

Take $q=F_{6n+10}$ for any $n≥0$ and apply the [two changes of scale](ASYMMETRIC.md).
Write $Q=343q^4$ and let $A$ be the numerator of either the second word
or its reversal. Both are canonical. At denominator $pQ^2$ measure the
correction to the rescaled numerator by $s=|B-pQA|$. Throughout,
an admissible numerator is strictly between zero and the denominator,
is coprime to it and has ordinary partial quotients at most five.

## Exact results

* [`classification` and `attain`](Sharp.lean) cover **every** positive
  integer $p$. Within $0≤s≤37$, admissibility is equivalent to
  $s=1$ and $p≤6$. Both signs occur for every such multiplier.
  Reversing the second word at $n=0$ gives an admissible correction
  $+38$ at $p=5$, so the joint radius is sharp.
* [`no_convergent`](Sharp.lean) excludes any continuation preserving
  the whole convergent $A/Q$ when $7≤p≤37$. Either terminal expansion
  is allowed, and the remaining word has no length bound.
* [`seven_minimum`](Sharp.lean) uses the Euclidean quotient function
  from the pinned Formal Conjectures interface. For $p=7$ the least
  correction over **all** indices, both orientations and all admissible
  numerators is **218**. This is one minimum over the union. Each index
  has the same lower bound, and equality is proved at index zero.

The positive witness at the first index is

$$
55 \longmapsto 21175 \longmapsto 3138664375 \longmapsto
68958498412258984375,\qquad
B=7\cdot3138664375\cdot741569671+218=16292768155637194593.
$$

All three examples below use the forward orientation. The listed
corrections are attested values. Only the first is claimed minimal.

| Input $q$ | Third denominator $7Q^2$ | Signed correction |
|---:|---:|---:|
| 55 | 68958498412258984375 | +218 |
| 987 | 741691840805885184829875316503 | +19655 |
| 17711 | 7973168541051947974656764188559837080183 | +13011802 |

## The modular inequality

Let $R$ be the opposite numerator, so $AR≡-1\pmod Q$. Absorb the sign
of the correction into $P=±p$, giving $B=|PQA+s|$. For $s≥2$ take
$k=P\bmod s$. A certificate is a pair $(w,z)$ with $0<z<Q$,
$w≡kz\pmod s$ and

$$
E=wQ-sRz,\qquad |E|<Q,\qquad 7|E|(Qz+|E|)≤sQ^2.
$$

The integer $Y=(E-PQz)/s$ then satisfies $0<|Y|<pQ^2$ and
$(PQA+s)Y≡E\pmod{pQ^2}$. The certificate gives
$7|E||Y|≤pQ^2$. This contradicts the strict [Euclidean gap](Transfer.lean)
for a reduced fraction with digits at most five. The calculation in
[Barrier.lean](Barrier.lean) depends only on the class of $P$ modulo $s$,
so it covers arbitrarily large multipliers.

For $s=1$ the coefficient $Q$ already forces $p≤6$. The positive
construction exchanges the two terminal expansions and reverses the
middle block to produce opposite signs. Finally, a convergent followed
by a tail with continuants $x≥y$ gives $Q s=y≤x≤pQ$ by the
determinant identity. This puts every such continuation in the small
window when $p≤37$.

## Passing from finite tables to every index

[Windows.lean](Windows.lean) bounds $R/Q$ between the two column ratios
of a fixed prefix for all $n≥9$. Checking the affine error at the
endpoints suffices. [Offsets.lean](Offsets.lean) supplies the witnesses
for the first nine indices and 736 constant cases in the tail.
[Seven.lean](Seven.lean) handles the two classes $±7\bmod s$ for
$38≤s≤217$. A correction sharing a factor with the denominator cannot
give a reduced numerator.

Six classes require moving witnesses. [Moving.lean](Moving.lean)
applies the same unimodular prefix to a short integer pair and to the
remaining word. The absolute determinant is unchanged. The two-step
matrix has trace 322 and determinant one, so two consecutive values
on each parity propagate the residue relation indefinitely.

Run `bash check.sh`. The kernel checks both tables. Separately,
[`verify_tables.py`](verify_tables.py) reconstructs their integers
by Euclidean division, and [`replay_sharp.py`](replay_sharp.py)
tests both signs and orientations independently.

This leaves open a third step at **every** index, indefinite iteration,
and the bound-five assertion for arbitrary powers of seven.
