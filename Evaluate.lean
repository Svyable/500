module

public import Collect

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

set_option maxHeartbeats 1500000 in
lemma evaluate (O U T P C : ℤ) :
    packet (table O U T P C) (code (1:K) (-1) (-1) (-1) 1 (-1)) =
        18 * (U:K) - 12 * (T:K) - 12 * (P:K) + 8 * (C:K) ∧
    packet (table O U T P C) (code (-1:K) 1 (-1) 1 (-1) (-1)) =
        6 * (U:K) - 16 * (P:K) + 8 * (C:K) ∧
    packet (table O U T P C) (code (-1:K) 1 (-1) (-1) (-1) 1) =
        6 * (P:K) - 6 * (T:K) := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [packet,table,F,Fin.sum_univ_succ,code,phi] <;> ring

end PrimeRota.Two
