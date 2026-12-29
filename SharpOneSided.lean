/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
One-sided at a dense comparison type; simultaneous pivot via heredity.
-/
module
public import SharpPrefix

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp

noncomputable section
open scoped Classical BigOperators

local instance (priority := 10000) realPointDecEq (I : Type) : DecidableEq (I → ℝ) := Classical.decEq _

variable {d : ℕ} {ι α β : Type}

def compareType (x y : Point d) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ y i≤x i

lemma compare_mem {x y : Point d} {i : Fin d} :
    i∈compareType x y ↔ y i≤x i := by simp [compareType]

lemma card_le_mul_fibers (S : Finset α) (T : Finset β) (f : α→β) (k : ℕ)
    (hmap : ∀ x∈S,f x∈T)
    (hcap : ∀ y∈T,(S.filter fun x↦f x=y).card≤k) :
    S.card ≤ T.card*k := by
  calc
    S.card = ∑ y∈T,(S.filter fun x↦f x=y).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _y∈T,k := Finset.sum_le_sum hcap
    _ = _ := by simp

def cap (e : Fin d → Fin l) (I : Finset (Fin d)) : ℕ :=
  ∏ i : Fin d, if i∈I then 1 else 2*2^(e i).val

lemma cap_pos (e : Fin d → Fin l) (I : Finset (Fin d)) :
    0<cap e I := by
  unfold cap
  exact Finset.prod_pos fun i _↦by split <;> positivity

lemma cap_pair (e : Fin d → Fin l) (I : Finset (Fin d)) :
    cap e I * cap e (Finset.univ\I) = 2^d * ∏ i : Fin d,2^(e i).val := by
  unfold cap
  rw [←Finset.prod_mul_distrib]
  calc
    (∏ i:Fin d, (if i∈I then 1 else 2*2^(e i).val) *
        (if i∈Finset.univ\I then 1 else 2*2^(e i).val)) =
        ∏ i:Fin d,2*2^(e i).val := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h:i∈I <;> simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib];simp

lemma plus_type_bound {F E : Finset (Point d)} (hEF : E⊆F)
    {e : Fin d → Fin (L F.card)} (he : ∀ x∈E,profile F x=e)
    (S : Finset (Point d)) (hS : S⊆E) (x : Point d) (I : Finset (Fin d))
    (hsgn : ∀ y∈S, ∀ i∈I,y i≤x i) :
    S.card ≤ (plusLabels E x).card * cap e I := by
  apply card_le_mul_fibers S (plusLabels E x) (pdiff x) (cap e I)
  · intro y hy
    apply Finset.mem_image.mpr
    exact ⟨y,hS hy,rfl⟩
  · intro u hu
    let U := S.filter fun y↦pdiff x y=u
    by_cases hU:U.Nonempty
    · obtain ⟨z,hz⟩ := hU
      have hzS := (Finset.mem_filter.mp hz).1
      have hzval := (Finset.mem_filter.mp hz).2
      have hsub : U⊆fixedSlice E I z := by
        intro y hy
        obtain ⟨hyS,hyval⟩ := Finset.mem_filter.mp hy
        apply Finset.mem_filter.mpr
        refine ⟨hS hyS,?_⟩
        intro i hi
        have hh := congrFun (hyval.trans hzval.symm) i
        change max (x i-y i) 0 = max (x i-z i) 0 at hh
        rw [max_eq_left (sub_nonneg.mpr (hsgn y hyS i hi)),
            max_eq_left (sub_nonneg.mpr (hsgn z hzS i hi))] at hh
        linarith
      have hh := (Finset.card_le_card hsub).trans (fixedSlice_bound hEF he I z)
      exact hh
    · have hzero : U.card=0 := Finset.card_eq_zero.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hU)
      have hh : U.card ≤ cap e I := by rw [hzero]; exact Nat.zero_le _
      exact hh

-- A comparison type retains a large opposite projection at each end.
lemma one_sided_card_fin (F : Finset (Point d)) (hF : F.Nonempty)
    (A : ℕ) (hA : ∀ x∈F,(plusLabels F x).card≤A) :
    F.card ≤ 2^(3*d) * (L F.card)^(2*d) * A^2 := by
  obtain ⟨E,hE,hEF,hregular,e,he⟩ := exists_profile_class F hF
  let type : Point d × Point d → Finset (Fin d) := fun z↦compareType z.1 z.2
  obtain ⟨I,_,hC,hCsize⟩ := large_fiber (E×ˢE)
    (Finset.univ : Finset (Finset (Fin d))) (hE.product hE) type
    (fun _ _↦Finset.mem_univ _)
  let C := (E×ˢE).filter fun z↦type z=I
  have hCsize' : E.card*E.card ≤ 2^d*C.card := by
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hCsize
    convert hCsize using 3
    unfold C
    ext z
    simp only [Finset.mem_filter]
  have hCfst : ∀ z∈C,z.1∈E := fun z hz↦
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hCsnd : ∀ z∈C,z.2∈E := fun z hz↦
    (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have hrow : C.card≤E.card*(A*cap e I) := by
    apply card_le_mul_fibers C E Prod.fst (A*cap e I) hCfst
    intro x hx
    let U := C.filter fun z↦z.1=x
    let S := U.image Prod.snd
    have hUS : U.card=S.card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hs
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) hs
    have hS : S⊆E := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact hCsnd p (Finset.mem_filter.mp hp).1
    have hsgn : ∀ y∈S,∀i∈I,y i≤x i := by
      intro y hy i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      have hx' := (Finset.mem_filter.mp hp).2
      have hp' : compareType p.1 p.2=I := (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).2
      rw [←hx']
      exact compare_mem.mp (hp'.symm ▸ hi)
    have hb := plus_type_bound hEF he S hS x I hsgn
    have hh : U.card ≤ A*cap e I := by
      rw [hUS]
      exact hb.trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
        (Finset.image_subset_image hEF)).trans (hA x (hEF hx))))
    exact hh
  have hcol : C.card≤E.card*(A*cap e (Finset.univ\I)) := by
    apply card_le_mul_fibers C E Prod.snd (A*cap e (Finset.univ\I)) hCsnd
    intro y hy
    let U := C.filter fun z↦z.2=y
    let S := U.image Prod.fst
    have hUS : U.card=S.card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hs
      exact Prod.ext hs ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm)
    have hS : S⊆E := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      exact hCfst p (Finset.mem_filter.mp hp).1
    have hsgn : ∀ x∈S,∀i∈Finset.univ\I,x i≤y i := by
      intro x hx i hi
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      have hy' := (Finset.mem_filter.mp hp).2
      have hp' : compareType p.1 p.2=I := (Finset.mem_filter.mp
        (Finset.mem_filter.mp hp).1).2
      have hnot : ¬p.2 i≤p.1 i := by
        intro h
        exact (Finset.mem_sdiff.mp hi).2 (hp' ▸ compare_mem.mpr h)
      rw [←hy']
      exact (lt_of_not_ge hnot).le
    have hb := plus_type_bound hEF he S hS y (Finset.univ\I) hsgn
    have hh : U.card ≤ A*cap e (Finset.univ\I) := by
      rw [hUS]
      exact hb.trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
        (Finset.image_subset_image hEF)).trans (hA y (hEF hy))))
    exact hh
  have hm₁ : E.card ≤ 2^d*A*cap e I := by
    apply Nat.le_of_mul_le_mul_left _ hE.card_pos
    calc
      E.card*E.card ≤ 2^d*C.card := hCsize'
      _ ≤ 2^d*(E.card*(A*cap e I)) := Nat.mul_le_mul_left _ hrow
      _ = E.card*(2^d*A*cap e I) := by ring
  have hm₂ : E.card ≤ 2^d*A*cap e (Finset.univ\I) := by
    apply Nat.le_of_mul_le_mul_left _ hE.card_pos
    calc
      E.card*E.card ≤ 2^d*C.card := hCsize'
      _ ≤ 2^d*(E.card*(A*cap e (Finset.univ\I))) := Nat.mul_le_mul_left _ hcol
      _ = E.card*(2^d*A*cap e (Finset.univ\I)) := by ring
  obtain ⟨x,hx⟩ := hE
  have hb := profile_product_le (hEF hx) (he x hx)
  have hcaps : cap e I*cap e (Finset.univ\I) ≤ 2^d*F.card := by
    rw [cap_pair]
    exact Nat.mul_le_mul_left _ hb
  have hm : E.card^2 ≤ 2^(3*d)*A^2*F.card := by
    calc
      E.card^2 ≤ (2^d*A*cap e I)*(2^d*A*cap e (Finset.univ\I)) := by
        simpa [pow_two] using Nat.mul_le_mul hm₁ hm₂
      _ = (2^d)^2*A^2*(cap e I*cap e (Finset.univ\I)) := by ring
      _ ≤ (2^d)^2*A^2*(2^d*F.card) := Nat.mul_le_mul_left _ hcaps
      _ = _ := by
        rw [show 3*d=d*2+d by omega,pow_add,pow_mul]
        ring
  have hn : F.card^2 ≤ (2^(3*d)*(L F.card)^(2*d)*A^2)*F.card := by
    calc
      F.card^2 ≤ ((L F.card)^d*E.card)^2 := by
        exact Nat.pow_le_pow_left hregular _
      _ = ((L F.card)^d)^2*E.card^2 := by ring
      _ ≤ ((L F.card)^d)^2*(2^(3*d)*A^2*F.card) := Nat.mul_le_mul_left _ hm
      _ = _ := by
        rw [←pow_mul,show 2*d=d*2 by omega]
        ring
  apply Nat.le_of_mul_le_mul_right _ hF.card_pos
  simpa [pow_two] using hn

lemma exists_one_sided_fin (F : Finset (Point d)) (hF : F.Nonempty) :
    ∃ x∈F, lnCard F / 2 - (3*(d:ℝ)/2)*Real.log 2 -
          (d:ℝ)*Real.log (L F.card:ℝ) ≤ lp F x := by
  obtain ⟨x,hx,hmax⟩ := F.exists_max_image (fun x↦(plusLabels F x).card) hF
  refine ⟨x,hx,?_⟩
  let A := (plusLabels F x).card
  have hA : 0<A := (plus_nonempty hF x).card_pos
  have h := log_nat_le hF.card_pos (one_sided_card_fin F hF A hmax)
  rw [log_nat_mul _ _ (Nat.mul_pos (pow_pos (by decide : 0<2) _) (pow_pos (L_pos _) _)) (pow_pos hA _),
      log_nat_mul _ _ (pow_pos (by decide : 0<2) _) (pow_pos (L_pos _) _),
      log_nat_pow 2 (by decide), log_nat_pow (L F.card) (L_pos _),
      log_nat_pow A hA] at h
  push_cast at h
  unfold lnCard lp
  change _ ≤ Real.log (A:ℝ)
  linarith

lemma exists_one_sided [Fintype ι] (F : Finset (ι→ℝ)) (hF : F.Nonempty) :
    ∃ x∈F, lnCard F / 2 - (3*(Fintype.card ι:ℝ)/2)*Real.log 2 -
        (Fintype.card ι:ℝ)*Real.log (L F.card:ℝ) ≤ lp F x := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let U := F.image (renumber e)
  have hU := hF.image (renumber e)
  have hc : U.card=F.card := Finset.card_image_of_injective _ (renumber_injective e)
  obtain ⟨y,hy,hb⟩ := exists_one_sided_fin U hU
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨x,hx,?_⟩
  rw [show lp U (renumber e x)=lp F x from (local_renumber e F x).1] at hb
  simpa [lnCard,hc] using hb

-- For d>=1 there is one pivot with the same logarithmic lower on both counts.
lemma common_pivot [Fintype ι] (hd : 0<Fintype.card ι)
    (F : Finset (ι→ℝ)) (hF : F.Nonempty) :
    ∃ x∈F, lnCard F/2-(Fintype.card ι:ℝ)*R F.card≤lp F x ∧
      lnCard F/2-(Fintype.card ι:ℝ)*R F.card≤lm F x := by
  let d := Fintype.card ι
  let threshold : ℝ := lnCard F/2-(d:ℝ)*R F.card
  let P := F.filter fun x↦lp F x<threshold
  let N := F.filter fun x↦lm F x<threshold
  have hbad : ∀ S : Finset (ι→ℝ), S⊆F →
      (∀ x∈S,lp F x<threshold) → 4*S.card<F.card := by
    intro S hSF hsmall
    by_contra hneg
    have hsize : F.card≤4*S.card := by omega
    have hS : S.Nonempty := Finset.card_pos.mp (by
      have hp := hF.card_pos
      by_contra h; omega)
    obtain ⟨x,hx,hxbound⟩ := exists_one_sided S hS
    have hc := log_nat_le hF.card_pos hsize
    rw [log_nat_mul 4 S.card (by decide) hS.card_pos] at hc
    have h4 : Real.log (4:ℝ)=2*Real.log 2 := by
      rw [show (4:ℝ)=2^(2:ℕ) by norm_num,Real.log_pow]; norm_num
    norm_num at hc
    rw [h4] at hc
    have hL : Real.log (L S.card:ℝ)≤Real.log (L F.card:ℝ) :=
      log_nat_le (L_pos _) (L_mono (Finset.card_le_card hSF))
    have hdm : (1:ℝ)≤d := by exact_mod_cast hd
    have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤d by positivity)
    have hgap : Real.log 2+(3*(d:ℝ)/2)*Real.log 2≤4*(d:ℝ)*Real.log 2 := by
      nlinarith [mul_nonneg (by linarith : 0≤(d:ℝ)-1) h2.le]
    have hxF := hsmall x hx
    have hmono := lp_mono hS hSF x
    unfold threshold at hxF
    rw [R_eq] at hxF
    unfold lnCard at *
    nlinarith [hxbound,hmono,hxF,hc,hmul,hgap]
  have hP : 4*P.card<F.card := hbad P (Finset.filter_subset _ _)
    (fun x hx↦(Finset.mem_filter.mp hx).2)
  have hN : 4*N.card<F.card := by
    let G := F.image Neg.neg
    let S := N.image Neg.neg
    have hG : G.Nonempty := hF.image _
    have hgc : G.card=F.card := Finset.card_image_of_injective _ neg_injective
    have hsc : S.card=N.card := Finset.card_image_of_injective _ neg_injective
    have hSF : S⊆G := Finset.image_subset_image (Finset.filter_subset _ _)
    by_contra hneg
    have hsize : G.card≤4*S.card := by rw [hgc,hsc]; omega
    have hS : S.Nonempty := Finset.card_pos.mp (by
      rw [hgc] at hsize
      by_contra h; omega)
    obtain ⟨x,hx,hxbound⟩ := exists_one_sided S hS
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hmono := lp_mono hS hSF (-y)
    rw [show lp S (-y)=lm N y from local_neg N y] at hxbound
    rw [show lp S (-y)=lm N y from local_neg N y,
        show lp G (-y)=lm F y from local_neg F y] at hmono
    have hc := log_nat_le hG.card_pos hsize
    rw [log_nat_mul 4 S.card (by decide) hS.card_pos,hgc] at hc
    have h4 : Real.log (4:ℝ)=2*Real.log 2 := by
      rw [show (4:ℝ)=2^(2:ℕ) by norm_num,Real.log_pow]; norm_num
    norm_num at hc
    rw [h4] at hc
    have hL : Real.log (L S.card:ℝ)≤Real.log (L F.card:ℝ) :=
      log_nat_le (L_pos _) (L_mono (by rw [←hgc];exact Finset.card_le_card hSF))
    have hdm : (1:ℝ)≤d := by exact_mod_cast hd
    have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤d by positivity)
    have hgap : Real.log 2+(3*(d:ℝ)/2)*Real.log 2≤4*(d:ℝ)*Real.log 2 := by
      nlinarith [mul_nonneg (by linarith : 0≤(d:ℝ)-1) h2.le]
    have hsmall := (Finset.mem_filter.mp hy).2
    change lm F y<threshold at hsmall
    unfold threshold at hsmall
    rw [R_eq] at hsmall
    unfold lnCard at *
    nlinarith [hxbound,hmono,hsmall,hc,hmul,hgap]
  have hgood : (F\(P∪N)).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : P∪N⊆F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum := Finset.card_union_le P N
    have hc := Finset.card_sdiff_of_subset hsub
    have hp := hF.card_pos
    omega
  obtain ⟨x,hx⟩ := hgood
  refine ⟨x,(Finset.mem_sdiff.mp hx).1,?_⟩
  have hnot := (Finset.mem_sdiff.mp hx).2
  constructor
  · apply le_of_not_gt
    intro hh
    exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1,hh⟩))
  · apply le_of_not_gt
    intro hh
    exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1,hh⟩))

end
end Erdos539Sharp
