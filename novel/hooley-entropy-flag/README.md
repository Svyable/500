# Entropy-flag harvest — Yoon Erdős–Hooley Δ (donor, not ours)

Donor: Hoonseok Yoon, `hoonseokyoon/erdos-hooley-delta` pin
`bede9e4a24888f9be8faa1dbd2a95299c33bcd53`, Apache-2.0 (LICENSE +
NOTICE; PrimeNumberTheoremAnd adapted modules Apache-2.0 credited).
External registered result (Palomar 2026-12-22-000076 per watch);
**not ours, not independently replayed by this lane** (API audit only:
README, PROOF-MAP, Challenge, formalization.yaml, Entropy, Separation).
Self-assessed review, no independent human review claimed by donor.
Toolchain Lean v4.35.0-rc2 / Mathlib `06535612`, 950 modules,
donor-reported build + leanchecker + standard axioms.

## Statement audit (exact)

Six headline theorems in `Challenge.lean` (299 lines, Mathlib-only,
sorry placeholders by design; `Solution.lean` identical signatures):
`not_conjectureOne` (FGK Conjecture 1 disproved,
η(x) < 0.354 < 27/76 ≤ ζ⁻ ≤ ζ⁺), `conjectureTwo_holds` (integers,
permutations, monic polynomials uniform in field size),
`sharp_separation` (K_* ≈ 24.6838 max of s_k/β_k, equality iff k=3,
gap ≤ 24.66 for k≥4), `exponent_interval`
(355538522968107721958409/10^24 < ζ ≤ 359429856288303485668645/10^24),
`sharp_orders`, `pareto_bounded`. Deferred by donor: tighter upper
ζ ≤ 0.3555417 (hand transfer + C++ cert, not Lean), weighted z≠1,
full-range Pareto lower, layer law, depth-6 lower bound (Submission 2).
Trap: flag normalization (general → binary-generated strictly
increasing flags) is a written argument in Paper I; Lean bridges the
two normalized nominal `EntropyFlag` structures fieldwise.

## Mechanism extracted

`EntropyFlag k r`: strictly growing rational row spaces
V₀<…<V_r in ℚ^k above the diagonal, each spanned by its cube points,
descending stage times, probability laws supported on V_i.
Subflag test W (monotone, diagonal ≤ W_i ≤ V_i) pays
`rankCost = finrank V_i − finrank W_i` and gains `cosetEntropy`
(partition entropy of the law modulo W_i). Weak entropy:
`∑ stageLength·(cosetEntropy − rankCost) ≥ 0` for every test W.
Engine (`Rigidity/Entropy.lean`): conditioning on a refinement
cannot increase conditional partition entropy
(`entropyConditioning`, via posterior-ratio ≤ 1 + log ≤ ratio−1);
revealing coordinates last-to-first, missing pivots are determined
by quotient+suffix (`missingReveals`), so missing-pivot entropy
telescopes against the potential
`f i = H(joint Q (A i)) − H(A i)` (`quotientChain`).

## Bridge to our rank-loss spine (plan, never status)

| Yoon | matching / Kleitman packet spine |
|---|---|
| stage i, stageLength | layer / packet, dual weight |
| V_i row space | shifted family span / packet fibre space |
| subflag test W | compression / subfamily test |
| rankCost | codimension / omission rank lost |
| cosetEntropy | log-multiplicity of fibres |
| weakEntropy ≥ 0 | dual-certificate surplus ≥ 0 |
| quotientChain telescope | packet gains ≤ potential drop |

`EntropyFlagSpine.lean` (core Lean, scaled-integer form) proves the
interface: stagewise payment ⇒ surplus ≥ 0; surplus ≥ 0 ⇒ weighted
cost ≤ weighted entropy; gain ≤ potential-drop ⇒ total gain ≤
f₀−f_n; single unpaid stage falsifier; exact-payment boundary.
It imports nothing from Yoon and claims nothing about Δ.

## Wall

No donor replay (950 modules, v4.35.0-rc2 vs our v4.36 pins);
real-valued entropy/log layer not ported — scaled-integer interface
only. Next flip: instantiate stages/tests on e(16,5) cert rows or
matching StoredOK packets and check surplus sign per test; a
negative-surplus test there is the exact falsifier of the clone.
