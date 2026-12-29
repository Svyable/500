/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import SharpReduction
public import Mathlib.Data.Int.Interval
@[expose] public section
namespace Erdos539Sharp
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
open scoped Classical
noncomputable section
local instance (priority := 10000) boundaryDecEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _

private lemma box (m : ℤ) : ∃ F : Finset (ZVec Unit),
    F.card = (m+1).toNat ∧ (intDiff F).card ≤ (m + 1 - -m).toNat := by
  let f : ℤ → ZVec Unit := fun a _ => a
  let F := (Finset.Icc (0:ℤ) m).image f
  have hinj : Function.Injective f := fun _ _ h => congrFun h ()
  have hc : F.card = (m+1).toNat := by
    unfold F
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    simp
  have hd : intDiff F ⊆ (Finset.Icc (-m:ℤ) m).image f := by
    intro x hx
    unfold intDiff at hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    unfold F at ha hb
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    simp only [Finset.mem_Icc] at hu hv
    exact Finset.mem_image.mpr ⟨u-v,Finset.mem_Icc.mpr (by omega),rfl⟩
  refine ⟨F,hc,?_⟩
  have hh := (Finset.card_le_card hd).trans Finset.card_image_le
  rw [Int.card_Icc] at hh
  exact hh

/-- The dimension bound cannot simply be rounded down to log₂ K. -/
theorem floor_fails :
    ∃ (F : Finset (ZVec Unit)) (K : ℝ), F.Nonempty ∧ 1 ≤ K ∧
      ((intDiff F).card:ℝ) ≤ K * F.card ∧
      ∀ I : Finset Unit, (I.card:ℝ) ≤ Real.log K / Real.log 2 →
        16*K^3*(F.image (mask I)).card < (F.card:ℝ) := by
  obtain ⟨F,hc,hh⟩ := box 128
  norm_num at hc hh
  have hn : F.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨F,257/129,hn,by norm_num,?_,?_⟩
  · rw [hc]
    have h := (show ((intDiff F).card:ℝ) ≤ 257 by exact_mod_cast hh)
    linarith
  · intro I hi
    have hlt : Real.log ((257:ℝ)/129) / Real.log 2 < 1 := by
      rw [div_lt_iff₀ log2_pos,one_mul]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hzero : I.card < 1 := by exact_mod_cast hi.trans_lt hlt
    have he : I = ∅ := Finset.card_eq_zero.mp (by omega)
    have hu : F.image (mask I) ⊆ {(0:ZVec Unit)} := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_singleton.mpr (by funext i; simp [mask,he])
    have hb : ((F.image (mask I)).card:ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hu).trans_eq (Finset.card_singleton _)
    rw [hc]
    linarith

#print axioms floor_fails
end
end Erdos539Sharp
