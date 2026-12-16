# Erdős #738 package: finite Gyárfás–Sumner + compactness ⇒ exact FC statement

**Label: transport/composition. No new mathematics, no novelty or priority
claim.** The substantive theorem is the finite Gyárfás–Sumner Lean
certificate by **Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael
Steiner** ([RaphaelSteiner21/gyarfas-sumner@403d60e](https://github.com/RaphaelSteiner21/gyarfas-sumner/tree/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104),
Apache-2.0, PALOMAR-2026-12-16-000053). The donor authors state that while
they provided high-level guidance, all new ideas in their proof are due to
the LLMs they used; their human-written exposition is pending.

This package proves the exact [Formal Conjectures #738 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/738.lean)
`Erdos738.erdos_738`: a triangle-free graph with infinite chromatic number
contains every finite tree as an induced subgraph. Route: donor finite
theorem at clique bound `k = 2` gives one uniform colour bound for every
finite induced subgraph; Mathlib de Bruijn–Erdős compactness
(`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`) colours the whole
graph, contradiction.

## Layout

- `Erdos738Challenge.lean` — exact FC statement, `sorry` by design (comparator).
- `Erdos738Solution.lean` — bridge (`erdos738_bridge`, donor signature
  verbatim as hypothesis), composed `Erdos738.erdos_738`, controls
  (positive/boundary/falsifier: uniformity of the bound is load-bearing).
- `Erdos738Audit.lean` — `#print axioms` for the composed theorem, bridge
  and controls; standard three only.
- `comparator.json`, `formalization.yaml` — Palomar-ready, honestly scoped
  as composition of the donor theorem. **Not submitted**; submission and any
  upstream Formal Conjectures PR are Sven's clicks.
- Donor and Mathlib are pinned lake git dependencies
  (donor `403d60e`, Mathlib `fc4f59e`, Lean `v4.36.0`); no donor source is
  copied into this repo.

## Build

```bash
lake exe cache get   # Mathlib cache
lake build           # builds donor GSProof from source + this package
```

CI: `.github/workflows/erdos738-package.yml` (exact-head, warnings fatal,
zero sorry/admit/native_decide grep on solution closure files in this repo,
axiom audit). The donor dependency builds from source in CI; its own
sorry-freedom was independently replayed at the pinned commit.
