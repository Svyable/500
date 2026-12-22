import Attain
import Blocks

namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}

/-- Fully sensitive also at the opposite corner, in the normalization of 'nine'. -/
def Returns (f : Finset ι → Bool) : Prop := ∀ i, f (univ.erase i) = true

/-- One-sided cap on the negative fourth differences. Negative values are allowed. -/
def Capped (f : Finset ι → Bool) : Prop := ∀ s, s.card = 4 → top f s ≤ 1

/-- A sharp restricted minimum, including the exact equality criterion. -/
theorem restricted (h : Full f) (p : Degree 4 f) (n : Fintype.card ι = 9)
    (u : Returns f) (r : Capped f) :
    27 ≤ count f ∧
    (count f = 27 ↔ mass f = 288 ∧ ∀ s, s.card = 4 → top f s = 0 ∨ top f s = 1) := by
  have a := (nine h p n).2.1
  have t : defects f = pairs f := by simp [defects,pairs,show ∀ i, f (univ.erase i) = true from u]
  rw [t] at a
  obtain ⟨w,d,e⟩ := spectrum p
  have b := fourthSum h e d n (nine h p n).1
  have link : (∑ s, if s.card = 4 then top f s else 0) = ∑ s, if s.card = 4 then w s else 0 := by
    apply sum_congr rfl
    intro s _
    split
    · exact top_eq e d s (by assumption)
    · rfl
  rw [← link] at b
  have v := identity h e d
  dsimp only at v
  rw [n,t,(nine h p n).1] at v
  norm_num at v
  have pn : 0 ≤ pairs f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> decide
  have l (s : Finset ι) (_ : s ∈ (univ : Finset (Finset ι))) :
      (if s.card = 4 then top f s else 0) ≤
      (if s.card = 4 ∧ top f s ≠ 0 then (1:ℤ) else 0) := by
    by_cases k : s.card = 4
    · by_cases z : top f s = 0
      · simp [z]
      simpa [k,z] using r s k
    simp [k]
  have low := sum_le_sum l
  unfold count
  refine ⟨by omega,?_⟩
  constructor
  · intro c
    have m : mass f = 288 := by omega
    refine ⟨m,fun s k => ?_⟩
    have e := (sum_eq_sum_iff_of_le l).mp (by omega) s (mem_univ _)
    by_cases z : top f s = 0
    · exact .inl z
    exact .inr (by simpa [k,z] using e)
  · rintro ⟨m,v⟩
    rw [← show (∑ s, if s.card = 4 then top f s else 0) =
        ∑ s, if s.card = 4 ∧ top f s ≠ 0 then (1:ℤ) else 0 from by
      apply sum_congr rfl
      intro s _
      by_cases k : s.card = 4
      · rcases v s k with j|j <;> simp [j,k]
      simp [k]]
    omega

theorem blockSupport {κ : Type} [Fintype κ] [DecidableEq κ]
    {B : κ → Finset ι} {x : Finset ι} (p : Degree 4 f) (h : Separate B)
    (u : ∀ i, f (symmDiff x (B i)) ≠ f x) (n : Fintype.card κ = 9) :
    19 ≤ count (changes f x B) :=
  improved (blockFull u) (blockDegree p x h) n

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem witness :
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ Returns f ∧ Capped f ∧ count f = 27 := by
  refine ⟨example9,exampleFull,exampleDegree,?_,?_,exampleCount⟩
  · unfold Returns; decide +kernel
  · unfold Capped; decide +kernel

#print axioms restricted
#print axioms blockSupport
#print axioms witness
end FourBias
