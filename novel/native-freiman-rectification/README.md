# Native finite Freiman rectification and representation fibers

Classical Freiman rectification; not a claim of novel mathematics. The source uses the native Mathlib arbitrary-order `IsAddFreimanIso` relation and `Finset.addEnergy` rather than a parallel definition.

- `signed_pool_rectification` uses the native finite free integer basis and rounded coefficients in Proof Atlas #554 on the union of the alphabet and a recursive finite pool of all sums of up to n signed terms, including zero. The generated span homomorphism commutes with arbitrary multiset sums; injectivity and strict order are only asserted on the finite pool.
- `native_freiman_iso`: one increasing f, native Freiman isomorphism at each order k≤n.
- `word_fiber_eq`: exact ordered-word representation fiber counts at every sum and every k≤n, with the same native Freiman map. This is not merely support cardinality or an energy bound.
- `addEnergy_eq_of_freiman` is generic over additive commutative monoids; any native order-2 isomorphism on the union preserves the exact native cross-energy of both sets. `real_energy_to_int` instantiates it.
- `multiset_unique_iff_of_freiman`: multiset uniqueness of equal k-term sums transfers both ways, matching the finite B_h predicate used in Formal Conjectures #241 (k=2 also covers Sidon). No native FC source imported and no interval-size result.

Exact regression compares {0,1,3} and {0,1,4}: both have energy 15; the ordered triples summing to 3 number 4 and 1 respectively. Pair energy cannot stand in for higher-order fibers. Independent exact integer-vector control (512 subsets of [-1,1]^2, orders 0..3) checked 2048 cases and 19806 nonempty fiber counts under common code 100a+141b. All agreed.

Credit: classical Freiman modeling and Terence Tao's Additive Combinatorics notes Lemma 2.4; native Mathlib FreimanHom and Energy, Proof Atlas #552/#554. No rank/diameter bound, no new priority claim. Lean 4.36.0 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
