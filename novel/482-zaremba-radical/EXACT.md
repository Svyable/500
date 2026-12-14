# Exact worst digit under denominator descent

For integers k,t ≥ 2, take any q ≥ 2 and reduced A/(tq) strictly between zero and one. Require every ordinary continued fraction digit after the initial zero to be ≤ k, using the expansion ending in a digit ≥ 2. Replace the fraction by (A mod q)/q. The **maximum output digit** over all such q,A is

$$
M(k,t)=tk+2\lfloor t\alpha_k\rfloor,\qquad
\alpha_k=(\sqrt{k^2+4k}-k)/2.
$$

Equality occurs for arbitrarily large q. For instance 79/208 has digits [2,1,1,1,2,1,1,1,2] after zero, and reduction by four gives 27/52 with maximum digit 12.

The Lean statements in [Transfer.lean](Transfer.lean) use an exact integer specification. Put H(a,b) = a² + kab − kb². The unique nonnegative integer j with H(j,t) < 0 < H(j+1,t) is the floor above, since H increases in its first nonnegative argument and its positive root is tα. The elementary identification with the real radical is written. Lean works entirely with natural numbers and modular arithmetic.

| Theorem in ProofAtlas500.Transfer | Content |
|---|---|
| threshold | Such a strict cut exists for every k,t ≥ 2. Equality at a rational slope would descend to a smaller denominator. |
| residue_upper | Every output digit is at most tk+2j. Only the upper cut is required. |
| residue_exact | For every N there is q>N and a reduced input within the alphabet whose output contains tk+2j. |
| residue_saturation_iff | The previous value t(k+2)−2 is attainable exactly for t ≤ k+1. |
| descend_cut | The minimax at q is at most tk+2j if the minimax at tq is at most k. |

[Solution.lean](Solution.lean) exposes the last result through Publication.descent_cut in the pinned Formal Conjectures convention. The lower bound is for the specified numerator rule. It allows a smaller digit bound at q when one changes the numerator. The unrestricted Zaremba conjecture remains open here.

## Upper bound

Use the Euclidean frames and the alignment argument of [DESCENT.md](DESCENT.md). A purported output digit above tk+2j forces the two scaled coordinates to coincide with those of an input convergent. Write the two determinant equations

$$
q=PV+RU=pV+Ru,\quad u\equiv U\pmod V,\quad 0\le U\le V.
$$

The digit under test is floor(P/R). The original adjacent remainders are p,tR, with adjacent coefficient magnitudes u,tV. The output multiplier Y is the reduction of the signed input multiplier X.

The new ingredient is a pair of quadratic forms H and J(a,b) = b² − kab − ka². For w=a+db with 1 ≤ d ≤ k,

$$
H(b,w)\le J(a,b),\qquad J(b,w)\le H(a,b).
$$

Starting from the canonical last digit ≥ 2 gives strict negativity for both forms on every nonempty right tail. Consequently p < (tk+j+1)R. On the left the initial pair (0,1) has J=1. The signs alternate, so H(u,tV) ≤ 1 and a positive value requires X = −A modulo tq.

If u ≥ (j+1)V, the upper cut forces H(u,tV) ≥ V². The sole exception therefore has V=1, u=j+1 and negative sign. It requires U=1, since U=0 would mean the initial output frame, with positive sign, forcing q to divide 2R despite 0 < 2R < q. In every case u ≤ jV+U, using the congruence above. Substitution gives P < (tk+2j+1)R.

## Attainment

Start with a bounded word ending in 2 whose denominator is divisible by t. A run of ones achieves the required congruence by periodicity modulo t. Prefix repeated pairs [1,k] in multiples of their return time modulo t. Each pair preserves H exactly while the denominator grows. Write the resulting tail as u/(tV). Because H(j,t) ≤ −1, the inequality u ≤ jV would force H(u,tV) ≤ −V², impossible for large V.

Mirror this word C about the central digit k to form reverse(C), k, C. The continuant gives denominator tq with

$$
b=ktV+u,\qquad q=bV+Vu.
$$

Unimodularity supplies a signed residue W with WV = V and Wu = −b modulo q. If all output digits were smaller than tk+2j, the same alignment argument would give a reduced frame with remainder and coefficient both V, preceding coefficient a < V and preceding remainder p. Then u ≡ a modulo V, so u ≥ jV+a. From pV+Va=bV+Vu the digit floor(p/V) is at least tk+2j, a contradiction.

## Context and replay

Related work includes Lagarias and Shallit, *Linear Fractional Transformations of Continued Fractions with Bounded Partial Quotients*, and Pierre Stambul, *Continued Fractions with Bounded Partial Quotients*, Proc. AMS (2000). The distinction here is the exact finite rational residue map, including endpoint digits and denominator divisibility. No priority claim is made.

Run `bash check.sh` for the project build, axiom audit, kernel replay and independent checks. Run `python3 replay_residue.py` for the exhaustive check through input denominator 1000 and the mirrored examples alone.
