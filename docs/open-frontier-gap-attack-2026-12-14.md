# Open-problem gap attack — 2026-12-14

This is a flip-lemma board, not an announcement that any open problem is solved. Do not promote a partial theorem or computation to a full resolution.

## Ranked targets

| Priority | Open problem | Exact present gap | One result that changes the outcome |
| --- | --- | --- | --- |
| 1 | #399 Trifference | Tracked 31 <= T(10) <= 40. The 40-word heavy incidence moments alone are consistent (Lean witness in novel/399-trifference-moment/HeavyDesign.lean). | Prove there is no completion of the necessary heavy incidence constraints to **all ternary pair and triple constraints**, or construct a genuine 32-word code. |
| 2 | #476 Rota basis | The prime-successor vector theorem in novel/476-prime-successor is not the general arbitrary-matroid conjecture. Sparse-board exchanges and characteristics 2/3 remain hard. | Uniform matroid exchange across sparse and dense boards without determinant or characteristic assumptions. |
| 3 | #339 Erdos matching at (r,n,k)=(8,25,3) | An integer dual bound and exhaustive certificate exist, but the complete shrinking/pair-inequality reduction and link recursion remain written. | Formalize exact certificate interpretation and reduction with a kernel-checkable verifier for every shifted family. |
| 4 | #517 unrestricted Fabry gaps | Finite order/lower-order cases in Svyable/erdos-517 are classical. Infinite order is still uncovered. | Global defect transport or a new value-distribution argument with no order hypothesis. |
| 5 | #460 full reciprocal divergence | Proper-only average and finite sieve results in Svyable/erdos-460 do not settle same-n full-sum uniformity. | Same-endpoint weighted blocker-cover contradiction that works for every n, not merely almost all n. |
| 6 | #426 Coven–Meyerowitz tilings | Sparse phase and two-point complements are formalized, but a global common complement and root-order transport are missing. | Prove the needed common-complement and root-order hypotheses in the actual donor algebra, not under an invalid quantifier swap. |

## Today's #399 two-sided attack

**Shortening side — unconditional Lean lemma:** Shortening.lean proves preservation of the ternary trifference property when deleting words with one chosen symbol and erasing that coordinate. If three distinct words survive, the erasure is injective. The explicit two-survivor collision witness means any cardinality-based shortening proof must handle the small case separately. This still does not establish the full finite cardinal inequality 2T(n) <= 3T(n-1) in Lean.

**Moment side — exact constructive falsifier:** HeavyDesign.lean lists 40 distinct subsets of ten positions, exactly twenty size-three and twenty size-four subsets, with each position in fourteen blocks and each distinct pair in four. Lean decides the complete specification, with no axioms. Hence the heavy-only second-moment equations cannot exclude 40. The witness does not supply light symbols or a trifferent code; it does not prove that T(10)=40.

**Next flip:** incorporate all 3-by-3 symbol-pair cells and the actual three-word condition, then seek a noncompletion certificate that can be replayed in Lean. Alternatively establish the missing partner-mark chain to convert the conditional T(11) <= 59 argument into an unconditional theorem modulo Kurz's T(9) input.

## Standards and provenance

Every result is PURE only after exact-head Lean exit 0, zero admissions and custom axioms, standard axiom audit, and independent replay. Otherwise label WRITTEN, COMPUTATIONAL, CONDITIONAL, or FALSIFIED.

Background:
- Trifference small-length status: https://www.sciencedirect.com/science/article/pii/S2666657X24000053
- 31-word code and T(10) range: https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html
- Recent asymptotic trifference bounds: https://arxiv.org/abs/2611.33212
- Svyable source boundaries: novel/399-trifference-moment/README.md; novel/476-rota-six/WALL.md; novel/339-matching-r8-tail/README.md; Svyable/erdos-517/NOTES.md; Svyable/erdos-460/README.md.
