/-
Replay audit of an existing proof of formal-conjectures' `Erdos110.erdos_110.variants.de_bruijn_erdos`.

Proof (not vendored; CI clones it at a fixed commit):
  https://github.com/veljjanoski/erdos110-palomar
  commit 1cb8f2b3cc84a293b58a33e96d4cbecfd22f799b (Daniel Veljjanoski, Nov 1 2026, Apache-2.0)
  linked from google-deepmind/formal-conjectures PR #7755 (open).
Mathematics: de Bruijn and Erdős (1951) compactness, via Mathlib's
`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`, then a fewest-vertices
non-`(n-1)`-colourable finite subgraph.

This file restates the formal-conjectures statement verbatim (FC main 5f2098d,
`FormalConjectures/ErdosProblems/110.lean`) under a separate name, proves it from the
cloned solution, and prints the transitive axioms of both declarations.
-/
import Solution

namespace Erdos110ReplayAudit

/-- Verbatim statement of `Erdos110.erdos_110.variants.de_bruijn_erdos` (FC main 5f2098d). -/
theorem fc_statement {V : Type*} (G : SimpleGraph V)
    (hG : G.chromaticNumber = ⊤) (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = (n : ℕ∞) :=
  Erdos110.erdos_110.variants.de_bruijn_erdos G hG n hn

end Erdos110ReplayAudit

#print axioms Erdos110.erdos_110.variants.de_bruijn_erdos
#print axioms Erdos110ReplayAudit.fc_statement
