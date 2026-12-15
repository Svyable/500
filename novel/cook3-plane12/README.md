# Atlas 320 · Order-12 residual: quantitative fractional stability

**Verdict: NOT SOLVED, order 12 not decided; unrestricted existence
open.** Builds on the landed family exclusion (5.16×10⁹ labelled
ternary constructions) and the residual-40-lines fractional collapse
(PR #16, open at writing): exact squared mass 520 forces the
130×40 residual incidence integral. This packet proves the
**quantitative** version, shrinking the residual to a finite,
certifiable rounding gap.

## Reduction

Scaled entries `x = a/D ∈ [0,1]` (common denominator `D`). Lean
`entry_stability`, sharp at `a = D/2` and at endpoints:

```
D · min(a, D−a) ≤ 2 · a(D−a)
```

Summed over the 5200 residual entries (`list_stability`) and divided
by `D²`: `Σ min(x,1−x) ≤ 2δ`, where `δ = 520 − Σx²` is the
Gram-trace defect. So a fractional residual with defect `δ` is
within total rounding distance `2δ` of an integral matrix.
Consequences (written): `δ < 1/4` ⇒ every row rounds to sum exactly
4; `δ < 1/8` ⇒ rounded Gram off-diagonals are forced to 1 (each
column rounding error `≤ 2δ`, pairwise Gram error `≤ 4δ < 1/2`).
`countFar_le` (Markov) bounds entries far from integral by the
defect. Exact collapse is the `δ = 0` endpoint (`entry_collapse`).
Uniform control `x ≡ 1/10`: row/col sums correct, Gram off-diagonal
`13/10 ≠ 1`, defect `δ = 468`, rounding distance 520 ≤ 936 — far
outside the certifiable window, as it must be.

Finite/certifiable gap: an exact-rational residual candidate with
`δ < 1/8` **rounds to a decomposition** (then the written equivalence
reconstructs a plane with maximal arc); failure to find one is a
bounded exact search, not a fractional escape hatch. Fractional
extension beyond the 40×13 residual is impossible in the same way:
any fractional plane incidence with exact Gram trace collapses.

## Verification

| Check | Result |
|---|---|
| Lean 4.36.0 core, `-DwarningAsError=true` | exit 0 |
| `sorry/admit/native_decide/axiom` | none |
| Axioms (4 theorems) | ⊆ {propext, Quot.sound} |
| Independent checker `../cook3-check_all.py` (+`-O`) | entry stability exhaustive `D≤40`; sharp `a=D/2`; uniform Gram `13/10≠1`, `δ=468`; list+Markov on 5200 entries, `D∈{2,3,10,97}` |
| Falsifiers | `a>D` breaks statement form; uniform control outside window |

## Residual / next attack

Still needs: a candidate STS(27) + class cover (flat-profile pool),
then either the forced nonjoined spectrum `48¹,8³⁹,(−4)⁹⁰` test or
exact-cover/SAT for the 40×13 decomposition — now with a certified
rounding threshold (`δ<1/8`) for any LP/SDP-produced candidate.
Excluding maximal arcs outright, and planes without such an arc,
remain open.
