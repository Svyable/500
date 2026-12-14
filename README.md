# Exact menu size for rank-three Rota
After seeing two bases, choose a menu of permutations of the second basis. An opponent sees the menu before choosing the final basis. Exactly one option is necessary and sufficient if the ring is local and cubing is injective in its residue field; otherwise a local ring needs exactly four. No menu works over a nonlocal nonzero commutative ring. The first basis is kept in its given order. This is not the unrestricted Rota basis conjecture.

`Challenge.lean` specifies the game using only Mathlib. The separate `Solution.lean` imports the proof from [PR #82](https://github.com/Svyable/500/pull/82). The rank-three immediate-play obstruction in [Bollen–Draisma, Remark 4.1](https://arxiv.org/abs/1312.5953v3) is prior work. This package makes no claim of priority. Sven Hardy Benson directed the research; AI agents substantially assisted the mathematical and formal development.

Run `lake exe cache get`, `lake --wfail build Solution`, and `lake comparator --config=comparator.json` with Lean 4.36.0. The sole Challenge placeholder is not imported by the Solution.
