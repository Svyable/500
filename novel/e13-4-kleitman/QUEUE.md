# Scout queue — Dec 13 2026 (odds are estimates, not evidence)

## #339 novelty audit: Bence-Muk arXiv:2612.17085 (Dec 10 2026)
- Main theorem (Lean-formalized): Erdős matching `k=3`, `r∈{4,5,6}`,
  all `n≥3r-1`, via pair-inequality LP certificates.
- Remark 6.1: `r=7` certificates `(7,21)`, `(7,22)` exactly tight,
  author-checked, **not** Lean-formalized; gives `f(n;7,3)=U(n,7)`
  for `n≥22`, EMC `k=3,r=7` all `n≥20`. Label: CLAIM /
  author-checked computational, not independently replayed by us.
- Verdict: `r=7` theorem + LP tightness are **not novel** (priority
  Bence-Muk). Remaining: first Lean formalization of `r=7`,
  independent certificate replay, smaller certificate, `r=8`.

## Queued targets
| target | exact flip | odds / label |
|---|---|---|
| EMC `k=3,r=8`, base `n=25`, target `U=591261` | pair-inequality LP at `(8,25)` exactly tight + exact dual certificate; then `r=7` chain + link recursion gives all `n≥23` | LP tight ~65–75%, full Lean ~25–35%; novel theorem if certified |
| 4-uniform EMC small `s`, first gap `s=3` (`k=4`), base `n=17`, cover 1379 vs clique 1365 | `j`-tuple inequality LP tight at `(4,17)` (2380 vars) + `r=3` theorem + recursion | LP tight ~50–60%; Babanskyy all-`s` CLAIM (Hexagon 2610.00607, unrefereed) caps label at formalization/verification unless audit fails it |
| Ellis–Filmus–Friedgut Conjecture I (inertia bound tight) | counterexample downset with inertia `≥Δ+1`, or tight matrix for all downsets; test LaPierre 89/92-point witnesses first (non-shifted search space) | counterexample ~30–40%; Conj. H already refuted CLAIM (LaPierre 2612.00756), do not queue H |
| Bollobás–Erdős–Tuza maximum version `h(G)=o(n)` for `α(G)≥cn` | proof for some `c<1/2`, or parametric counterexample `h≥δn`; finite search cannot settle | full resolution <5%; theory lane only |

Recommended order: `r=8` LP tightness test → 4-uniform `s=3` base LP
in parallel → `r=7` Lean formalization (labeled Bence-Muk's theorem)
→ EFF-I on LaPierre witnesses → BET theory.
