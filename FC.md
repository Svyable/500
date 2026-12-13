# Formal Conjectures review copy

**Suggested title**

feat(Wikipedia/RotaBasisConjecture): add online and offline prime-successor cases

**Suggested description**

Add two solved variants to the existing Rota file. In dimension $p+1$ over
a field of prime characteristic $p$, the offline result uses the existing
finite-rank and linear-independence formulation. For odd $p$, the online
variant permits the next basis and its row index to depend on previous
placements. Each permutation is chosen before play continues.

The online predicate is included in full. At zero moves it requires a
complete board and a nonzero determinant in every column. The general
matroid and vector-space conjectures remain open in this file.

The full proofs were developed with substantial AI assistance. The
[merged sources](https://github.com/Svyable/500/tree/66a3ac10ec5550137e9a09e5691edcc7ba56f157/novel/476-prime-successor)
include the argument and replay instructions. I checked both statements
against the standalone Challenge and built
`FormalConjectures.Wikipedia.RotaBasisConjecture` with warnings fatal.

---

## Before opening upstream

[Review the one-file change](https://github.com/Svyable/formal-conjectures/compare/dafc97c41c5b3807281840878d096534769e7876...52de1ef6f9d87acb772264f82af37919cd10e906)
and the [pinned statement build](https://github.com/Svyable/500/actions/runs/49178200924).
The fork has no new `formal_proof` link yet. After Palomar registers both
theorems, attach that entry to each of the two new declarations and rerun
the changed-module check. The [upstream guide](https://github.com/google-deepmind/formal-conjectures/blob/dafc97c41c5b3807281840878d096534769e7876/PROOFS.md)
requires an actual registry entry. Leave the general conjectures and the
existing solved variants unchanged.

The fork uses FC's statement-only convention. Each new `by sorry` stands
for an externally verified result. The proof development and kernel
audit live on Svyable/500. No upstream PR has been opened by this staging work.
