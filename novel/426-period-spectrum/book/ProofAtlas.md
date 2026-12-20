# ProofAtlas editorial note

**Proposed related result** · Any five, but never all six  
Sven Hardy Benson · Integer tilings · AI-assisted research and formalization

Please consider the following as a related result beside “Coven–Meyerowitz Tiling Conjecture for Finite Sets of Integers” in the [Top 500](https://www.proofatlas.ai/open-problems/). The ranking changes across editions.

Six distinct 3990-element integer tiles have the following property. After deletion of any one tile, the remaining five share a unique-representation complement of least period 15,924,090. No complement with that least period works for all six. Thus the bound by the number of distinct prime divisors, valid in a single-shift model, fails for arbitrary tiles at period m(m+1). All six share the ordinary lattice complement 3990ℤ.

The example concerns simultaneous complements with a prescribed least period. It makes no claim to resolve the listed T2 question. For T2 itself, please credit **Jitendra Prajapati** for his [proof](https://arxiv.org/abs/2609.22280) and [original Lean formalization](https://github.com/infinityscroll/coven-meyerowitz-t2/tree/46d697305f341e62fa11aa3f5deee20bbf3e4914).

- [Two-page proof](SixTiles.pdf) and [editable source](SixTiles.typ)
- [Lean theorem](../Grid.lean) · `Atlas426.Newman.Grid.counterexample`
- [Scope and related work](NOVELTY.md)
- [Standalone verification project](https://github.com/Svyable/500/tree/palomar/six-tiles-3990)

No claim of smallest example, exact Helly number, historical priority or independent human review.
