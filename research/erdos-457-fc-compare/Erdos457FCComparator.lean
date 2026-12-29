/-
Copyright 2026 Sven Hardy Benson. Apache-2.0.
AI-assisted exact type comparison against pinned Formal Conjectures.
The FC theorem is mentioned only by type_of%; no proof of the target from its body.
-/
import FormalConjectures.ErdosProblems.«457»
import Erdos457Native

/-!
# Exact Formal Conjectures comparison for Erdős 457

The independently verified coefficient-one upper-bound proof has the same type as the
pinned FC statement. Only declaration types are used from FC, not its proof bodies.
-/

open Filter
open scoped Topology

namespace Erdos457FCComparison

/-- The native carrier and the actual FC carrier are definitionally identical. -/
theorem q_defeq (n : ℕ) (k : ℝ) :
    Erdos457Native.q n k = Erdos457.q n k := rfl

/-- Bidirectional type comparison: no mathematical translation or weakened endpoint. -/
theorem exact_statement_equiv :
    (type_of% @Erdos457Native.upper) ↔
    (type_of% @Erdos457.erdos_457.variants.upper) := Iff.rfl

/-- A typed implication from the independent theorem to the exact FC target. -/
theorem native_to_fc :
    (type_of% @Erdos457Native.upper) →
    (type_of% @Erdos457.erdos_457.variants.upper) :=
  exact_statement_equiv.mp

/-- Kernel proof at the exact FC declaration type; the FC theorem's body is unused. -/
theorem exact_upper : type_of% @Erdos457.erdos_457.variants.upper :=
  native_to_fc Erdos457Native.upper

#print axioms q_defeq
#print axioms exact_statement_equiv
#print axioms native_to_fc
#print axioms exact_upper
#print axioms Erdos457Native.upper

end Erdos457FCComparison
