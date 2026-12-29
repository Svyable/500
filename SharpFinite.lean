/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Main new fixed-dimensional local theorem.
-/
module
public import SharpOrthant
public import SharpAlgebra

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators

def complementP {ι:Type} [Fintype ι] (P:Finset ι) : Finset ι :=
  Finset.univ\P

lemma comp_mem {ι:Type} [Fintype ι] {P:Finset ι} {i:ι} :
    i∈complementP P ↔ i∉P := by simp [complementP]

def flipSideP {ι:Type} [Fintype ι] (P:Finset ι) :
    SideP (complementP P) ≃ SideN P where
  toFun i := ⟨i.val,comp_mem.mp i.property⟩
  invFun i := ⟨i.val,comp_mem.mpr i.property⟩
  left_inv i := Subtype.ext rfl
  right_inv i := Subtype.ext rfl

def flipSideN {ι:Type} [Fintype ι] (P:Finset ι) :
    SideN (complementP P) ≃ SideP P where
  toFun i := ⟨i.val,by
    by_contra h
    exact i.property (comp_mem.mpr h)⟩
  invFun i := ⟨i.val,fun h↦comp_mem.mp h i.property⟩
  left_inv i := Subtype.ext rfl
  right_inv i := Subtype.ext rfl

theorem growth_dimension (d : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι=d → 0<d →
      ∀ F : Finset (ι→ℝ),F.Nonempty →
      ∃ x∈F,alpha d*lnCard F-loss d F.card≤localLog F x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro ι inst hd hdpos F hF
    by_cases hdone:d=1
    · obtain ⟨x,hx,hxg⟩ := scalar_local (hd.trans hdone) F hF
      refine ⟨x,hx,?_⟩
      rw [hdone,alpha_one,one_mul]
      have hl := loss_ge hdpos F.card
      rw [hdone] at hl
      nlinarith [R_ge_log2 F.card,log2_pos]
    have hd₂ : 2≤d := by omega
    obtain ⟨z,hz,hmax⟩ := F.exists_max_image (fun x↦localLog F x) hF
    let M := localLog F z
    refine ⟨z,hz,?_⟩
    change alpha d*lnCard F-loss d F.card≤M
    have hM : ∀ x∈F,localLog F x≤M := hmax
    by_cases hs:lnCard F≤64*(d:ℝ)*R F.card
    · exact (small_scale hdpos hF.card_pos hs).trans (elementary_local hF z)
    have hlarge : 64*(d:ℝ)*R F.card < lnCard F := lt_of_not_ge hs
    obtain ⟨x₀,hx₀,hpx,hmx⟩ := common_pivot (show 0<Fintype.card ι by rw [hd];exact hdpos) F hF
    rw [hd] at hpx hmx
    have hlocal := hM x₀ hx₀
    unfold localLog at hlocal
    have hsum : lp F x₀+lm F x₀≤2*M := by linarith
    have hpu : lp F x₀≤2*M-lnCard F/2+(d:ℝ)*R F.card := by linarith
    have hmu : lm F x₀≤2*M-lnCard F/2+(d:ℝ)*R F.card := by linarith
    obtain ⟨P,E,hE,hEF,hsize,hdown,hup⟩ := large_orthant F hF x₀
    have hsize' : F.card≤2^d*E.card := by simpa [hd] using hsize
    have hme := log_nat_le hF.card_pos hsize'
    rw [log_nat_mul _ _ (by positivity) hE.card_pos,
        log_nat_pow 2 (by decide)] at hme
    have hm : lnCard F-(d:ℝ)*Real.log 2≤lnCard E := by
      unfold lnCard
      norm_num at hme
      linarith
    let p := Fintype.card (SideP P)
    let q := Fintype.card (SideN P)
    have hpq : p+q=d := (split_dims P).trans hd
    by_cases hp0:p=0
    · have hnone : ∀i:ι,i∉P := by
        intro i hi
        have h : Nonempty (SideP P) := ⟨⟨i,hi⟩⟩
        have hh := Fintype.card_pos_iff.mpr h
        change 0<p at hh
        omega
      have hcard := pure_minus_card hEF x₀ (fun y hy i↦hup y hy i (hnone i))
      have hml := lnCard_le_of_card_le hE hcard
      change lnCard E≤lm F x₀ at hml
      have hbound : 3*lnCard F/4-(d:ℝ)*Real.log 2/2-(d:ℝ)*R F.card/2≤M := by
        linarith
      exact pure_scale hd₂ hF.card_pos hlarge hbound
    by_cases hq0:q=0
    · have hall : ∀i:ι,i∈P := by
        intro i
        by_contra hi
        have h : Nonempty (SideN P) := ⟨⟨i,hi⟩⟩
        have hh := Fintype.card_pos_iff.mpr h
        change 0<q at hh
        omega
      have hcard := pure_plus_card hEF x₀ (fun y hy i↦hdown y hy i (hall i))
      have hpl := lnCard_le_of_card_le hE hcard
      change lnCard E≤lp F x₀ at hpl
      have hbound : 3*lnCard F/4-(d:ℝ)*Real.log 2/2-(d:ℝ)*R F.card/2≤M := by
        linarith
      exact pure_scale hd₂ hF.card_pos hlarge hbound
    have hp : 0<p := Nat.pos_of_ne_zero hp0
    have hq : 0<q := Nat.pos_of_ne_zero hq0
    have finish : ∀ S : Finset ι,
        0<Fintype.card (SideP S) →
        Fintype.card (SideP S)≤Fintype.card (SideN S) →
        ((rows (splitSet S E)).card≤(plusLabels F x₀).card ∧
          (cols (splitSet S E)).card≤(minusLabels F x₀).card ∨
         (rows (splitSet S E)).card≤(minusLabels F x₀).card ∧
          (cols (splitSet S E)).card≤(plusLabels F x₀).card) →
        alpha d*lnCard F-loss d F.card≤M := by
      intro S hspos horder hcounts
      let a := Fintype.card (SideP S)
      let b := Fintype.card (SideN S)
      have ha : 0<a := hspos
      have hab : a≤b := horder
      have hb : 0<b := ha.trans_le hab
      have hdim : a+b=d := (split_dims S).trans hd
      have ha' : a < d := by omega
      have hb' : b < d := by omega
      have hGa : GrowthHyp (SideP S) (alpha a) (loss a F.card) F.card := by
        intro U hU hUN
        obtain ⟨u,hu,hg⟩ := ih a ha' (SideP S) rfl ha U hU
        refine ⟨u,hu,?_⟩
        linarith [loss_size_mono ha hUN]
      have hGb : GrowthHyp (SideN S) (alpha b) (loss b F.card) F.card := by
        intro U hU hUN
        obtain ⟨u,hu,hg⟩ := ih b hb' (SideN S) rfl hb U hU
        refine ⟨u,hu,?_⟩
        linarith [loss_size_mono hb hUN]
      let V := splitSet S E
      have hV : V.Nonempty := splitSet_nonempty S hE
      have hcV : V.card=E.card := splitSet_card S E
      have hVN : V.card≤F.card := by rw [hcV]; exact Finset.card_le_card hEF
      obtain ⟨v,hv,hgrow⟩ := local_product_growth V hV hVN
        (by linarith [(alpha_bounds ha).1]) (by linarith [(alpha_bounds hb).1]) hGa hGb
      have hmV := split_local_upper hE hEF S M hM v hv
      have hprod := hgrow.trans hmV
      have hVlog : lnCard V=lnCard E := by unfold lnCard;rw [hcV]
      rw [hVlog] at hprod
      have hxY : lnCard (rows V)+lnCard (cols V)≤2*M := by
        rcases hcounts with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
        · have h₁' := lnCard_le_of_card_le (rows_nonempty hV) h₁
          have h₂' := lnCard_le_of_card_le (cols_nonempty hV) h₂
          change lnCard (rows V)≤lp F x₀ at h₁'
          change lnCard (cols V)≤lm F x₀ at h₂'
          linarith
        · have h₁' := lnCard_le_of_card_le (rows_nonempty hV) h₁
          have h₂' := lnCard_le_of_card_le (cols_nonempty hV) h₂
          change lnCard (rows V)≤lm F x₀ at h₁'
          change lnCard (cols V)≤lp F x₀ at h₂'
          linarith
      have hY : lnCard (cols V)≤2*M-lnCard F/2+(d:ℝ)*R F.card := by
        rcases hcounts with ⟨_,hc⟩|⟨_,hc⟩
        · exact (lnCard_le_of_card_le (cols_nonempty hV) hc).trans hmu
        · exact (lnCard_le_of_card_le (cols_nonempty hV) hc).trans hpu
      have hlarge' : 64*((a+b:ℕ):ℝ)*R F.card<Real.log (F.card:ℝ) := by
        rw [hdim]
        exact hlarge
      have hm' : Real.log (F.card:ℝ)-((a+b:ℕ):ℝ)*Real.log 2≤lnCard E := by
        rw [hdim]
        exact hm
      have hY' : lnCard (cols V)≤2*M-Real.log (F.card:ℝ)/2+
          ((a+b:ℕ):ℝ)*R F.card := by rw [hdim];exact hY
      have hfin := mixed_scale ha hab hF.card_pos hlarge' hm' hxY hY' hprod
      rw [hdim] at hfin
      exact hfin
    by_cases horder:p≤q
    · exact finish P hp horder (Or.inl
        ⟨row_split_bound_plus hEF P x₀ hdown,col_split_bound_minus hEF P x₀ hup⟩)
    · let S := complementP P
      have ha : Fintype.card (SideP S)=q := Fintype.card_congr (flipSideP P)
      have hb : Fintype.card (SideN S)=p := Fintype.card_congr (flipSideN P)
      have hspos : 0<Fintype.card (SideP S) := by rw [ha];exact hq
      have horder' : Fintype.card (SideP S)≤Fintype.card (SideN S) := by
        rw [ha,hb]
        omega
      apply finish S hspos horder'
      exact Or.inr
        ⟨row_split_bound_minus hEF S x₀ (fun y hy i hi↦hup y hy i (comp_mem.mp hi)),
          col_split_bound_plus hEF S x₀ (fun y hy i hi↦hdown y hy i (by
            by_contra hn
            exact hi (comp_mem.mpr hn)))⟩

/-- The new finite-dimensional theorem with dimension-dependent exponent and controlled losses. -/
theorem finite_log_growth (d:ℕ) (hd:0<d) (F:Finset (Fin d→ℝ)) (hF:F.Nonempty) :
    alpha d*lnCard F-loss d F.card≤lnCard (posDiff F) := by
  obtain ⟨x,hx,hg⟩ := growth_dimension d (Fin d) (Fintype.card_fin d) hd F hF
  exact hg.trans (local_le_posDiff hx)

#print axioms finite_log_growth

end
end Erdos539Sharp
