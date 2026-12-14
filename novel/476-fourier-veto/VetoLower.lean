module

public import FourierBlockers
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace RotaVetoLeap
open Finset

def Covered (S : Finset (Fin 6)) (a b c : Fin 6) (veto : Fin 6 → Bool) : Prop :=
  ∀ t ∈ S, t = a ∨ t = b ∨ t = c ∨ veto t = true

instance (S : Finset (Fin 6)) (a b c : Fin 6) (veto : Fin 6 → Bool) :
    Decidable (Covered S a b c veto) := by
  unfold Covered
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem four_cover :
    ∀ S ∈ (univ : Finset (Fin 6)).powerset, S.card ≤ 4 →
      ∃ a b c z : Fin 6, a < b ∧ b < c ∧ Covered S a b c (fun t => decide (t = z)) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem five_cover :
    ∀ S ∈ (univ : Finset (Fin 6)).powerset, S.card ≤ 5 →
      ∃ a b c : Fin 6, ∃ i k : Fin 3, a < b ∧ b < c ∧
        Covered S a b c (fun t => decide (place t i = k)) := by
  decide

theorem four_loses {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1)
    (S : Finset (Fin 6)) (hs : S.card ≤ 4) :
    ∃ C : Matrix (Fin 3) (Fin 3) K, C.det ≠ 0 ∧
      ∃ z : Fin 6, ∀ t ∈ S, t ≠ z → ¬ CanComplete w C t := by
  obtain ⟨a,b,c,z,hab,hbc,hcover⟩ := four_cover S (mem_powerset.mpr (subset_univ _)) hs
  obtain ⟨_,C,hC,ha,hb,hc⟩ := simultaneous_three h hw hab hbc
  refine ⟨C,hC,z,?_⟩
  intro t ht nz
  rcases hcover t ht with e | e | e | e
  · simpa only [e] using ha
  · simpa only [e] using hb
  · simpa only [e] using hc
  · exact (nz (of_decide_eq_true e)).elim

theorem five_loses {K : Type*} [Field K] {w : K}
    (h : w ^ 2 + w + 1 = 0) (hw : w ≠ 1)
    (S : Finset (Fin 6)) (hs : S.card ≤ 5) :
    ∃ C : Matrix (Fin 3) (Fin 3) K, C.det ≠ 0 ∧
      ∃ i k : Fin 3, ∀ t ∈ S, place t i ≠ k → ¬ CanComplete w C t := by
  obtain ⟨a,b,c,i,k,hab,hbc,hcover⟩ := five_cover S (mem_powerset.mpr (subset_univ _)) hs
  obtain ⟨_,C,hC,ha,hb,hc⟩ := simultaneous_three h hw hab hbc
  refine ⟨C,hC,i,k,?_⟩
  intro t ht nz
  rcases hcover t ht with e | e | e | e
  · simpa only [e] using ha
  · simpa only [e] using hb
  · simpa only [e] using hc
  · exact (nz (of_decide_eq_true e)).elim

#print axioms four_loses
#print axioms five_loses
end RotaVetoLeap
