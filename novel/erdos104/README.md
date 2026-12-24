# Erdős 104 in general position

Write $G(n)$ for the maximum number of distinct unit circles containing at least three of
$n$ distinct planar points with no three collinear and no four concyclic.
Erdős asked for this maximum in [1975, page 2](https://www.renyi.hu/~p_erdos/1975-41.pdf).
All counts here use the existing FC definition, including the threshold of three.

## Results and scope

| Declaration | Content |
| --- | --- |
| `Erdos104.close_bound` | Three times the count is at most the number of ordered pairs of distinct points at distance at most two. No position hypothesis. |
| `Erdos104.gp_bound` | $3G(n)\le n(n-1)$ for all natural $n$. |
| `Erdos104.four`, `Erdos104.five` | $G(4)=G(5)=4$, including attainment via `IsGreatest`. |
| `Erdos104.linear_lower` | $G(n)\ge n-1$ for $n\ge4$. |
| `Erdos104.gp_subquadratic` | $G(n)=o(n^2)$ via [ThVerg's unrestricted theorem](https://github.com/ThVerg/erdos-98-101-102-104-588-655-lean/blob/00f18792b3c6700af903d51ef5d4102b4d655fd7/Proofs/Erdos104.lean). |

The elementary pair bound and the small unrestricted values are classical.
See H. Harborth and I. Mengersen, *Point sets with many unit circles*,
Discrete Mathematics 60 (1986), 193–197. The sharp values here require attaining examples
in general position. No novelty claim is made for those values.

[Construction.md](Construction.md) gives a stronger **written** lower bound
$G(4^k)\ge k4^k$ and its extension to intermediate sizes. The integer test in
`witness.py` independently checks three examples. The exact maximum in general and the
unrestricted three-halves question remain beyond these results.

## Why five points are special

Two distinct unit circles through a pair have centres summing to the sum of the pair.
Reflecting either centre in the midpoint gives the other candidate. Two circles meet at
most twice. This is the lemma `Five.mirror`.

Represent each counted circle by its triple. A pair lies in at most two triples.
If three triples share an anchor on four points, the centre identities give the fourth
unit circle. A fifth triple on five points would then have to reuse a saturated pair.

Otherwise, in the graph of complementary pairs on five vertices, all degrees are at
most two. Five edges would force a five-cycle. Its triples in cyclic order have centres
$u_i$ satisfying $u_i+u_{i+1}=x_i+x_{i+1}$, where $x_i$ is the middle point of
triple $i$. The alternating differences close after five steps, forcing $u_i=x_i$.
This contradicts radius one. The Lean proof checks the ten pair constraints, twenty
four-point implications and twelve unoriented cycles on the ten possible triples.

## How to keep growing

Start with the four-point example and a fifth point. Keep a unit circle with precisely
two marked points $a,b$. Add a new point $x$ on it. The circle now contains three marked points.
The other circle through $a,x$ has centre $a+x-c$, where $c$ is the old centre.
For an old point $y\ne a$ to lie on it, $x$ must lie on the unit circle with centre
$y+c-a$. This is a different circle, excluding at most two choices.
Similarly exclude old points, lines through pairs and circles through triples. There
are only finitely many forbidden choices. This maintains general position and leaves
a new circle with exactly two marked points.

## Replay

The workflow checks out the precise PR head. The finite proof job uses
[FC 41fb620](https://github.com/Svyable/formal-conjectures/commit/41fb62036c6ef73383f2ab65df0fb7d22b9bf81e)
and Lean 4.35.0. From that checkout run `lake exe cache get`, then
`lake --wfail build 'FormalConjectures.ErdosProblems.«104»'` and run this directory's
`verify.sh` with Bash. The script checks the axiom reports and changes the coefficient
three to four. The four-point example makes that change false.

The asymptotic job uses the original donor toolchain (Lean 4.33.1, FC 9097e2f).
It compiles the same Bounds.lean, checks the unrestricted theorem against the pinned
statement and audits the transfer. The FC problem declarations themselves contain
open questions. The proof files do not use any of those declarations as hypotheses.
