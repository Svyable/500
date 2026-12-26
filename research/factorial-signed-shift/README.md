# Uniform signed factorial-shift prime factors

## Certified result

For fixed real parameters θ ≥ 0 and c > 0 with θ + c < 1, there is a threshold N such that for every natural n ≥ N and every nonzero signed integer r satisfying |r| ≤ (n!)^θ,

`P⁺(|n! + r|) > c n log n.`

This is the actual unconditional Lean declaration `FactorialShift.factorial_uniform_prime_sharp` in `FactorialShiftSharp.lean`, where P⁺ is Mathlib's `Nat.maxPrimeFac`. The threshold is uniform in r. There is no coprimality, fixed-shift or sign restriction. The exponent-one boundary fails with r=1−n!, producing 1. The coefficient 1−θ is the coefficient certified by this argument; no assertion of optimality is made.

The signed difference estimate accounts for the gcd and the divided shift together. For each ε>0 it supplies one C with

`log(n!) ≤ C + (1+ε)(n log 4 + log rad(|n!+r|) + log |r|).`

For θ≥0, γ>0, θ+γ<1, it yields the uniform lower radical bound γ log(n!) ≤ log rad(|n!+r|). The actual Mathlib prime number theorem for the primorial then yields the coefficient above (rather than the elementary coefficient (1−θ)/log 4).

## Exact verification and reproduction

The proof sources were certified at [f924b06c7a504038561760354885b0a87d1e2414](https://github.com/Svyable/500/tree/f924b06c7a504038561760354885b0a87d1e2414), [run 51882895152](https://github.com/Svyable/500/actions/runs/51882895152). Core job 160406199239 and actual provider job 160406198873 both returned success, including warning-fatal direct source, fresh independent kernel replay and named standard-only audits. This cleanup retains those proof sources unchanged and removes superseded incompatible wrappers. The new exact-head workflow independently reruns the same gate.

From this directory, `lake exe cache get`, then `lake build`. The only default targets are the common core, PNT transfer and actual sharp wrapper. The exact independent replay command is `lake env leanchecker --fresh FactorialShiftSharp`; `lake env lean -DwarningAsError=true SharpAudit.lean` audits the actual endpoint and provider bridge. See the focused workflow for pinned dependency checks.

The old Lean 4.35.0 parent with elementary coefficient was independently verified at immutable [4971e5615ea39aad5e26aacbee009d70134b8b38](https://github.com/Svyable/500/tree/4971e5615ea39aad5e26aacbee009d70134b8b38), [run 51880542741](https://github.com/Svyable/500/actions/runs/51880542741). Its original provider and audit remain available through that pin, not in the present 4.36.0 package. This version supersedes it rather than asking users to build an incompatible historical wrapper.

## Sources and attribution

- Adam Henriksson, *Finiteness in the generalized Brocard–Ramanujan problem*, v4, 25 Dec 2026, [Zenodo](https://zenodo.org/records/25632062). Exact donor [ad-he-nx/brocard-ramanujan-lean @ 8c9e6242153a0a4dda1e1634cdc10e62b066869a](https://github.com/ad-he-nx/brocard-ramanujan-lean/tree/8c9e6242153a0a4dda1e1634cdc10e62b066869a). Its signed-bound core and logarithm/radical tools are imported unchanged. Root license CC BY 4.0 and OAI modules Apache-2.0; see donor [NOTICE](https://github.com/ad-he-nx/brocard-ramanujan-lean/blob/8c9e6242153a0a4dda1e1634cdc10e62b066869a/NOTICE.md). No donor code is redistributed.
- Actual abc: [Luke Sernau's edition @ 6b1a33c1a32933e35fb9584b09ac00f74f4eea16](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16), Apache-2.0, Alpöge et al./Claude, simplified by Luke Sernau. The exact radical-definition transport uses Mathlib's `Nat.radical_eq_prod_primeFactors` and enlarges the abc constant to max(K,1). No abc proof is duplicated.
- Mathlib v4.36.0 exact fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao, Ruben Van de Velde, Arend Mellendijk, Alastair Irving and PrimeNumberTheoremAnd contributors, `Mathlib.NumberTheory.LSeries.WeakPNT`. Bo Cowgill's `Nat.maxPrimeFac` and the elementary Chebyshev bound. All dependency pins in `lake-manifest.json`.
- Murty–Wong (2002), *The ABC conjecture and prime divisors of the Lucas and Lehmer sequences*, is classical fixed-shift context. We claim neither the first proof of abc nor novelty for +1 or the eleven Henriksson comparator endpoints. The uniform signed range is candidate-new pending specialist literature review; absence of an exact duplicate in the initial preflight is not a priority claim.

Independent finite arithmetic controls checked 5,638 signed shifts over n=2,…,10, including 4,342 noncoprime and 2,819 negative shifts. All divided-triple identities held. These checks are not tests of the unknown asymptotic threshold.
