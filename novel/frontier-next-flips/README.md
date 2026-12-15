# Frontier next flips — Dec 13 cycle (repeat cook)

Each lane: exact reduction or wall, Lean core exit 0 standard axioms,
independent checker with falsifiers, **NOT SOLVED** residual named.
No Palomar/upstream/external action. PR #28 (cook3) is merged and not
duplicated; these are the next flips after it. Matching r=8 first-four
patterns are PR #26 (exact four-head dual, green) — see
`matching-r8/README.md`, not re-solved here. e(13,4) compression is
integrated into `novel/e13-4-kleitman/E13.lean` (`E13.e13`
unconditional) in the same PR.

| Lane | Result | Residual / flip |
|---|---|---|
| e13 compression | `E13.e13` unconditional Lean | priority audit only |
| matching r8 first-4 | PR #26 dual denom 8, optimum 591261 | merge PR #26; then first-five/tail |
| Rota char2/3 | marked form divisible by 1536; divided form nonzero but termwise wall | non-marked identity / flag structure |
| trifference 14% | fixed-order contact moments saturate: contact = 3^n all k, normalized (8/9)^n at k=3 | full Schrijver SDP / integrality |
| Sidon one-band | exact scale: excess Omega(N^1/4) at W~sqrt(N); Singer saturates from below | profile forcing with o(N^1/4) error |
| order12 STS | candidate spectrum/class-cover counts tight; AG(3,3) passes positivity, ternary example fails (206 zero pairs) | candidate passing class-cover LP + delta<1/8 rounding |
| f3(14) profiles | aligned (3,5,3) CP-SAT row-incidence model INFEASIBLE at mark bound 300 (computational, solver-trusted, not Lean); remaining (3,6,4),(4,6,3),(3,7,3),(4,5,4) UNKNOWN at 180s each; packet enumeration timed out 900s | certify (3,5,3) unbounded/kernel, then remaining four; PR #57/#63/#51 in erdos-650 in flight |
| Zaremba c57 | continuant gaps >=3, gap=3 forces (2,5)/(5,2); 2-digit beam empty | seed word c=57 or uniform odd-step invariant |

Certify: `bash check.sh` (Lean 4.36 core, `-DwarningAsError`, axiom
audit, checker under `python3` and `python3 -O`).
