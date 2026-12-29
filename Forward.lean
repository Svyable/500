/-
Copyright 2026 Jaime Nistal and Sven Hardy Benson. AI-assisted.
SPDX-License-Identifier: Apache-2.0
Adapted from Nistal's SharpProduct.lean. Forward labels alone suffice.
-/
module
public import SharpOrthant
@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators
variable {ι κ : Type}

def Forward (ι : Type) (A c : ℝ) : Prop :=
  ∀ F : Finset (ι→ℝ), F.Nonempty → ∃ x∈F, A*lnCard F-c ≤ lp F x

theorem forward_product (E : Finset (LRPair ι κ)) (hE:E.Nonempty)
    {A B c₁ c₂ : ℝ} (hA:0≤A) (hB:0≤B)
    (hG₁:Forward ι A c₁) (hG₂:Forward κ B c₂) :
    ∃ z∈joined E, A*(lnCard E-lnCard (cols E)-Real.log 4)+
      B*(lnCard E-lnCard (rows E)-Real.log 4)-c₁-c₂ ≤ lp (joined E) z := by
  let m : ℝ := E.card
  let x : ℝ := (rows E).card
  let y : ℝ := (cols E).card
  have hm : 0<m := card_pos_real hE
  have hx : 0<x := card_pos_real (rows_nonempty hE)
  have hy : 0<y := card_pos_real (cols_nonempty hE)
  let G : ℝ := B*(Real.log m-Real.log x-Real.log 4)-c₂
  let heavy : (ι→ℝ) → Prop := fun u↦m≤2*x*(row E u).card
  let T := E.filter fun z↦heavy z.1 ∧ G≤lp (row E z.1) z.2
  have hTE : T⊆E := Finset.filter_subset _ _
  have hrowT : ∀ u∈rows E, ((row E u).card:ℝ) ≤
      2*(row T u).card + m/(2*x) := by
    intro u hu
    by_cases hheavy:heavy u
    · let S := (row E u).filter fun v↦lp (row E u) v<G
      have hSsmall : 2*S.card<(row E u).card := by
        by_contra hlarge
        have hsize : (row E u).card≤2*S.card := by omega
        have hS : S.Nonempty := Finset.card_pos.mp (by
          have := (row_nonempty hu).card_pos
          by_contra hz; omega)
        obtain ⟨v,hv,hvG⟩ := hG₂ S hS
        have hsizeR : m≤4*x*S.card := by
          have hh : ((row E u).card:ℝ) ≤ 2*S.card := by exact_mod_cast hsize
          have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*x by positivity)
          unfold heavy at hheavy
          nlinarith
        have hlog := Real.log_le_log hm hsizeR
        rw [show (4*x*(S.card:ℝ)) = 4*x*(S.card:ℝ) by rfl,
            Real.log_mul (by positivity) (by exact_mod_cast hS.card_pos.ne'),
            Real.log_mul (by norm_num) hx.ne'] at hlog
        have hGle : G≤B*lnCard S-c₂ := by
          unfold G lnCard
          nlinarith [mul_nonneg hB (show 0≤Real.log (4:ℝ)+Real.log x+
            Real.log (S.card:ℝ)-Real.log m by linarith)]
        have hmon := lp_mono hS (Finset.filter_subset _ _) v
        have hbad := (Finset.mem_filter.mp hv).2
        linarith
      have hroweq : row T u = (row E u)\S := by
        ext v
        constructor
        · intro hv
          have ht := Finset.mem_filter.mp (mem_row.mp hv)
          refine Finset.mem_sdiff.mpr ⟨mem_row.mpr ht.1,?_⟩
          intro hs
          exact (not_lt_of_ge ht.2.2) (Finset.mem_filter.mp hs).2
        · intro hv
          obtain ⟨hvR,hvS⟩ := Finset.mem_sdiff.mp hv
          apply mem_row.mpr
          apply Finset.mem_filter.mpr
          refine ⟨mem_row.mp hvR,hheavy,?_⟩
          apply le_of_not_gt
          intro hvbad
          exact hvS (Finset.mem_filter.mpr ⟨hvR,hvbad⟩)
      have hSsub : S⊆row E u := Finset.filter_subset _ _
      have hcard := Finset.card_sdiff_of_subset hSsub
      rw [hroweq]
      have hh : (row E u).card≤2*((row E u)\S).card := by omega
      have hh' : ((row E u).card:ℝ)≤2*((row E u)\S).card := by exact_mod_cast hh
      exact hh'.trans (le_add_of_nonneg_right (by positivity))
    · have hsmall : ((row E u).card:ℝ)≤m/(2*x) := by
        apply (le_div_iff₀ (by positivity)).mpr
        unfold heavy at hheavy
        nlinarith
      exact hsmall.trans (le_add_of_nonneg_left (by positivity))
  have hquarter : E.card≤4*T.card := by
    have hs := Finset.sum_le_sum hrowT
    have hmrows : (∑ u∈rows E,((row E u).card:ℝ))=m := by
      change _ = (E.card:ℝ)
      exact_mod_cast (card_eq_sum_rows E E (by intro u hu;exact hu)).symm
    have hTrows : (∑ u∈rows E,((row T u).card:ℝ))=T.card := by
      exact_mod_cast (card_eq_sum_rows E T hTE).symm
    rw [Finset.sum_add_distrib,←Finset.mul_sum,hmrows,hTrows,Finset.sum_const] at hs
    simp only [nsmul_eq_mul] at hs
    change m≤2*(T.card:ℝ)+x*(m/(2*x)) at hs
    have heq : x*(m/(2*x))=m/2 := by field_simp [hx.ne']
    rw [heq] at hs
    exact_mod_cast (show (E.card:ℝ)≤4*T.card by change m≤_;linarith)
  have hT : T.Nonempty := Finset.card_pos.mp (by
    have := hE.card_pos
    by_contra h; omega)
  obtain ⟨v₀,_,hC,hCsize⟩ := large_fiber T (cols E) hT Prod.snd (by
    intro z hz
    exact Finset.mem_image.mpr ⟨z,hTE hz,rfl⟩)
  let C := T.filter fun z↦z.2=v₀
  let U := C.image Prod.fst
  have hU : U.Nonempty := hC.image _
  have hCU : C.card=U.card := by
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hh
    exact Prod.ext hh ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hEU : E.card≤4*(cols E).card*U.card := by
    rw [← hCU, Nat.mul_assoc]
    exact hquarter.trans (Nat.mul_le_mul_left _ hCsize)
  obtain ⟨u₀,hu₀,huG⟩ := hG₁ U hU
  have hUV : ∀ u∈U,(u,v₀)∈T := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    have hp' := (Finset.mem_filter.mp hp).2
    have hh : (p.1,v₀)=p := Prod.ext rfl hp'.symm
    rw [hh]
    exact (Finset.mem_filter.mp hp).1
  have hp := joined_dir_lower true E U hU u₀ v₀ G (by
    intro u hu
    obtain ⟨he,_,hg⟩ := Finset.mem_filter.mp (hUV u hu)
    exact ⟨⟨v₀,mem_row.mpr he⟩,hg⟩)
  rw [dirLabels_true,dirLabels_true] at hp
  refine ⟨joinPair (u₀,v₀),Finset.mem_image.mpr ⟨_,hTE (hUV u₀ hu₀),rfl⟩,?_⟩
  have hEUreal : m≤4*y*(U.card:ℝ) := by
    dsimp [m,y]
    exact_mod_cast hEU
  have hlog := Real.log_le_log hm hEUreal
  rw [Real.log_mul (by positivity) (by exact_mod_cast hU.card_pos.ne'),
      Real.log_mul (by norm_num) hy.ne'] at hlog
  have hscale := mul_le_mul_of_nonneg_left hlog hA
  change lp U u₀+G ≤ lp (joined E) (joinPair (u₀,v₀)) at hp
  unfold G m x y at *
  unfold lnCard at *
  linarith only [hp,hscale,huG]
end
end Erdos539Sharp
