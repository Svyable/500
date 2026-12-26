# Uniform signed factorial-shift prime factors

Research checkpoint, verification pending. The fixed shift (+1) is the classical Murty–Wong consequence of abc (Erdős 977 factorial variant). The general uniform statement proved here is intended to allow a nonzero signed shift (r) varying with (n), `|r| <= (n!)^θ`, without any gcd assumption.

**Exact payment mechanism:** Henriksson's signed difference estimate gives, for each ε>0, one C with

`log(n!) <= C + (1+ε)(n log 4 + log rad(|n!+r|) + log |r|).`

The same offset budget pays the divided shift and the gcd. There is no second θ loss. Thus for θ≥0, γ>0 and θ+γ<1, eventually every nonzero shift in this power window satisfies `log rad(|n!+r|) >= γ log(n!)`.

Using Mathlib's elementary `log primorial(k) <= k log 4` and the explicit integral bounds on log factorial, this gives the actual maximum prime factor lower bound `P⁺(|n!+r|) > c n log n` uniformly for every positive c with θ+c log4<1. Both quantifiers are uniform in r; the threshold depends only on fixed coefficients.

The full coefficient `c<1−θ` is an exact transfer theorem with the explicitly named prime-number-theorem linear upper tariff as a hypothesis; it is not yet discharged at this pinned donor toolchain. The boundary θ=1 genuinely fails: r=1−n! produces 1.

## Sources and scope

- Adam Henriksson, *Finiteness in the generalized Brocard–Ramanujan problem*, v4, 25 Dec 2026, https://zenodo.org/records/25632062; pinned Lean donor https://github.com/ad-he-nx/brocard-ramanujan-lean/tree/8c9e6242153a0a4dda1e1634cdc10e62b066869a . `FactorialHeights.signed_bound`, `difference_bound`, logarithm/radical tools and `integer_abc` are imported, not copied or reproved. Donor source CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/) and its OAI modules Apache-2.0, with original notices and port credits in https://github.com/ad-he-nx/brocard-ramanujan-lean/blob/8c9e6242153a0a4dda1e1634cdc10e62b066869a/NOTICE.md . No donor code is redistributed in this wrapper.
- Imported OpenAI integer abc: exact donor upstream 25d68c071b4859f800ddbe07a3d51f37830104d2 (as attributed in Henriksson's port).
- Murty–Wong (2002), *The ABC conjecture and prime divisors of the Lucas and Lehmer sequences*, includes the fixed +1 bound. The project does not claim novelty for +1 or any of the donor's eleven comparator declarations.
- Mathlib 56a0058, Bo Cowgill's `Nat.maxPrimeFac`, and its Chebyshev/primorial bound.

The stronger uniform-shift statement is a direct extension of the signed difference estimate; literature and registry preflight found no exact duplicate, not a claim of priority. Kernel receipts, not this note, decide formal certification.

## Controls

An independent integer enumeration of all signed shifts 1 ≤ |r| ≤ floor(sqrt(n!)), n=2,…,10, checked 5,638 exact coprime divided triples, of which 4,342 had gcd greater than one and 2,819 had negative shifts. Every triple was correctly ordered for its sign, and the identity g·(|r|/g)=|r| held. These are arithmetic controls, not tests of the unknown asymptotic threshold. The exponent-one boundary is certified symbolically in `boundary_shift`.

The precise compatible PNT dependency gap: Mathlib's `Nat.tendsto_log_primorial_div_atTop` first appears at 99fb99cb24fb9e339255260a2090c4770563fa43 (Lean 4.36.0-rc2); this project intentionally retains the donor's exact 4.35.0 pin.

## Separate PNT composition child (pending replay)

Parent immutable #521 exact pin 4971e561 already passed both focused jobs, warning-fatal source, fresh independent kernel and eight audits. This child changes the Mathlib toolchain pin to v4.36.0 fc4f59e and attempts to re-elaborate the **same exact** imported Henriksson source (no copied donor code), specifically to import Mathlib's `Nat.tendsto_log_primorial_div_atTop`. It must pass the actual source and audit gates before the sharper coefficient can be called proven here. Prior 4.35.0 package remains unchanged in its own parent branch.

Mathlib credit: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao, Ruben Van de Velde, Arend Mellendijk, Alastair Irving, and PrimeNumberTheoremAnd contributors, `Mathlib.NumberTheory.LSeries.WeakPNT`, Apache-2.0. No proof of the classical PNT or ABC is duplicated.

Child source compatibility probe 91527f5 has compiled the exact donor ABC statement/radical core and actual Mathlib PNT transfer source at Lean 4.36.0 (focused run 51881743441, job 160402434075; final replay pending). The next run tests the full imported `integer_abc` donor proof together with the sharp endpoint, under the same exact source/dependency pins.

### Exact donor compatibility boundary and compatible replacement

The attempted full original Henriksson OAI proof port in run 51882103830 failed inside untouched old OAI sources: induction alternatives changed in Gauge/Exact, TensorPrice/Tensor and Tropical/Object; product projections in SpectralBooks/Rigidity; determinant API in Shared/Compound. The signed-bound core and exact PNT adapter compiled. The original 4.35.0 theorem remains fully certified in parent #521 unchanged.

For the sharper child only, we now instantiate Henriksson's same exact `Conjecture` using the separately ported actual ABC theorem `Theorems.abc` from Luke Sernau's Apache-2.0 edition, pinned https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16 . That edition's toolchain and every Mathlib dependency match fc4f59e. The sole new ABC bridge is the radical-definition identity using Mathlib's `Nat.radical_eq_prod_primeFactors`, plus enlarging the constant to max(K,1). Neither proof is copied or reproved. The old parent module `FactorialShift.lean` remains a historical source in this child but is not a default Lake target, because its direct incompatible import was replaced in `FactorialShiftSharp.lean`.
