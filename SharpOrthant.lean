/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Exact coordinate splitting around a pivot and scalar median base.
-/
module
public import SharpOneSided
public import SharpProduct
public import Mathlib.Data.Finset.Sort

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp
noncomputable section
open scoped Classical BigOperators

local instance (priority := 10000) orthantPointDecEq (I : Type) : DecidableEq (I→ℝ) := Classical.decEq _
local instance (priority := 10000) orthantPairDecEq (I J : Type) : DecidableEq ((I→ℝ)×(J→ℝ)) := Classical.decEq _

variable {ι : Type}

def signType [Fintype ι] (x y : ι→ℝ) : Finset ι :=
  Finset.univ.filter fun i↦y i≤x i

lemma large_orthant [Fintype ι] (F : Finset (ι→ℝ)) (hF:F.Nonempty)
    (x : ι→ℝ) :
    ∃ P : Finset ι, ∃ E : Finset (ι→ℝ), E.Nonempty ∧ E⊆F ∧
      F.card≤2^Fintype.card ι*E.card ∧
      (∀ y∈E,∀i∈P,y i≤x i) ∧
      (∀ y∈E,∀i∉P,x i≤y i) := by
  obtain ⟨P,_,hE,hcard⟩ := large_fiber F (Finset.univ : Finset (Finset ι))
    hF (signType x) (fun _ _↦Finset.mem_univ _)
  let E := @Finset.filter _ (fun y↦signType x y=P) (fun _↦Classical.propDecidable _) F
  have memE (y : ι→ℝ) : y∈E ↔ y∈F ∧ signType x y=P :=
    @Finset.mem_filter _ (fun y↦signType x y=P) (fun _↦Classical.propDecidable _) F y
  refine ⟨P,E,hE,(fun y hy↦((memE y).mp hy).1),?_,?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_finset] using hcard
  · intro y hy i hi
    have h : signType x y=P := ((memE y).mp hy).2
    have : i∈signType x y := h.symm ▸ hi
    simpa [signType] using this
  · intro y hy i hi
    have h : signType x y=P := ((memE y).mp hy).2
    apply le_of_not_ge
    intro hh
    exact hi (h ▸ (show i∈signType x y by simp [signType,hh]))

lemma pure_plus_card {F E : Finset (ι→ℝ)} (hEF:E⊆F) (x : ι→ℝ)
    (h : ∀ y∈E,∀ i,y i≤x i) : E.card≤(plusLabels F x).card := by
  apply Finset.card_le_card_of_injOn (pdiff x)
  · intro y hy
    exact Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩
  · intro y hy z hz he
    funext i
    have hh := congrFun he i
    change max (x i-y i) 0=max (x i-z i) 0 at hh
    rw [max_eq_left (sub_nonneg.mpr (h y hy i)),
        max_eq_left (sub_nonneg.mpr (h z hz i))] at hh
    linarith

lemma pure_minus_card {F E : Finset (ι→ℝ)} (hEF:E⊆F) (x : ι→ℝ)
    (h : ∀ y∈E,∀ i,x i≤y i) : E.card≤(minusLabels F x).card := by
  apply Finset.card_le_card_of_injOn (fun y↦pdiff y x)
  · intro y hy
    exact Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩
  · intro y hy z hz he
    funext i
    have hh := congrFun he i
    change max (y i-x i) 0=max (z i-x i) 0 at hh
    rw [max_eq_left (sub_nonneg.mpr (h y hy i)),
        max_eq_left (sub_nonneg.mpr (h z hz i))] at hh
    linarith

abbrev SideP (P : Finset ι) := {i : ι // i∈P}
abbrev SideN (P : Finset ι) := {i : ι // i∉P}

def splitEquiv (P : Finset ι) : (SideP P ⊕ SideN P) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun := fun i↦if hi:i∈P then Sum.inl ⟨i,hi⟩ else Sum.inr ⟨i,hi⟩
  left_inv := by
    intro i
    cases i with
    | inl i => simp [i.property]
    | inr i => simp [i.property]
  right_inv := by
    intro i
    by_cases h:i∈P <;> simp [h]

def splitPair (P : Finset ι) (x : ι→ℝ) : LRPair (SideP P) (SideN P) :=
  (fun i↦x i.val,fun i↦x i.val)

lemma splitPair_injective (P : Finset ι) : Function.Injective (splitPair P) := by
  intro x y h
  funext i
  by_cases hi:i∈P
  · exact congrFun (congrArg Prod.fst h) ⟨i,hi⟩
  · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩

def splitSet (P : Finset ι) (E : Finset (ι→ℝ)) :
    Finset (LRPair (SideP P) (SideN P)) := E.image (splitPair P)

lemma splitSet_card (P : Finset ι) (E : Finset (ι→ℝ)) :
    (splitSet P E).card=E.card :=
  Finset.card_image_of_injective _ (splitPair_injective P)

lemma splitSet_nonempty (P : Finset ι) {E : Finset (ι→ℝ)} (hE:E.Nonempty) :
    (splitSet P E).Nonempty := hE.image _

lemma joined_splitSet (P : Finset ι) (E : Finset (ι→ℝ)) :
    joined (splitSet P E)=E.image (renumber (splitEquiv P)) := by
  simp only [joined,splitSet,Finset.image_image]
  apply Finset.image_congr
  intro x hx
  funext i
  cases i <;> rfl

lemma split_dims [Fintype ι] (P : Finset ι) :
    Fintype.card (SideP P)+Fintype.card (SideN P)=Fintype.card ι := by
  rw [←Fintype.card_sum]
  exact Fintype.card_congr (splitEquiv P)

lemma row_split_bound_plus {F E : Finset (ι→ℝ)} (hEF:E⊆F) (P:Finset ι)
    (x:ι→ℝ) (h:∀ y∈E,∀i∈P,y i≤x i) :
    (rows (splitSet P E)).card≤(plusLabels F x).card := by
  let f : (ι→ℝ) → SideP P→ℝ := fun l i↦x i.val-l i.val
  have hsub : rows (splitSet P E)⊆(plusLabels F x).image f := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨pdiff x y,Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩,?_⟩
    funext i
    change x i.val-max (x i.val-y i.val) 0=y i.val
    rw [max_eq_left (sub_nonneg.mpr (h y hy i i.property))]
    ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma col_split_bound_minus {F E : Finset (ι→ℝ)} (hEF:E⊆F) (P:Finset ι)
    (x:ι→ℝ) (h:∀ y∈E,∀i∉P,x i≤y i) :
    (cols (splitSet P E)).card≤(minusLabels F x).card := by
  let f : (ι→ℝ) → SideN P→ℝ := fun l i↦x i.val+l i.val
  have hsub : cols (splitSet P E)⊆(minusLabels F x).image f := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨pdiff y x,Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩,?_⟩
    funext i
    change x i.val+max (y i.val-x i.val) 0=y i.val
    rw [max_eq_left (sub_nonneg.mpr (h y hy i i.property))]
    ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

-- Reversing the roles of the coordinate groups does not reverse the physical signs.
lemma row_split_bound_minus {F E : Finset (ι→ℝ)} (hEF:E⊆F) (P:Finset ι)
    (x:ι→ℝ) (h:∀ y∈E,∀i∈P,x i≤y i) :
    (rows (splitSet P E)).card≤(minusLabels F x).card := by
  let f : (ι→ℝ) → SideP P→ℝ := fun l i↦x i.val+l i.val
  have hsub : rows (splitSet P E)⊆(minusLabels F x).image f := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨pdiff y x,Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩,?_⟩
    funext i
    change x i.val+max (y i.val-x i.val) 0=y i.val
    rw [max_eq_left (sub_nonneg.mpr (h y hy i i.property))]
    ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma col_split_bound_plus {F E : Finset (ι→ℝ)} (hEF:E⊆F) (P:Finset ι)
    (x:ι→ℝ) (h:∀ y∈E,∀i∉P,y i≤x i) :
    (cols (splitSet P E)).card≤(plusLabels F x).card := by
  let f : (ι→ℝ) → SideN P→ℝ := fun l i↦x i.val-l i.val
  have hsub : cols (splitSet P E)⊆(plusLabels F x).image f := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨pdiff x y,Finset.mem_image.mpr ⟨y,hEF hy,rfl⟩,?_⟩
    funext i
    change x i.val-max (x i.val-y i.val) 0=y i.val
    rw [max_eq_left (sub_nonneg.mpr (h y hy i i.property))]
    ring
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma split_local_upper {F E : Finset (ι→ℝ)} (hE:E.Nonempty)
    (hEF:E⊆F) (P:Finset ι) (M:ℝ)
    (hM:∀ x∈F,localLog F x≤M) :
    ∀ z∈joined (splitSet P E),localLog (joined (splitSet P E)) z≤M := by
  rw [joined_splitSet]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hp,hm⟩ := local_renumber (splitEquiv P) E x
  unfold localLog
  rw [hp,hm]
  exact (localLog_mono hE hEF x).trans (hM x (hEF hx))

-- A scalar median in the one-dimensional coordinate space.
lemma scalar_local [Fintype ι] (hd:Fintype.card ι=1) (F:Finset (ι→ℝ))
    (hF:F.Nonempty) : ∃ x∈F, lnCard F-Real.log 2≤localLog F x := by
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.choice hι
  have huniq : ∀ i:ι,i=i₀ := by
    intro i
    exact (Fintype.card_le_one_iff.mp (show Fintype.card ι≤1 by omega)) i i₀
  let a : (ι→ℝ) → ℝ := fun x↦x i₀
  have ha : Function.Injective a := by
    intro x y h
    funext i
    simpa [a,huniq i] using h
  let S := F.image a
  have hS : S.Nonempty := hF.image _
  have hSc : S.card=F.card := Finset.card_image_of_injective _ ha
  let k := S.card/2
  have hk : k<S.card := by
    have := hS.card_pos
    unfold k
    omega
  let med : Fin S.card := ⟨k,hk⟩
  let emb := S.orderEmbOfFin (rfl : S.card=S.card)
  have hmed : emb med∈S := S.orderEmbOfFin_mem _ _
  obtain ⟨x,hx,hxm⟩ := Finset.mem_image.mp hmed
  have hplus : k+1≤(plusLabels F x).card := by
    let f : Fin (k+1) → (ι→ℝ) :=
      fun j↦fun _↦a x-emb ⟨j.val,by have := j.isLt;omega⟩
    have hf : Function.Injective f := by
      intro j j' hh
      have he := congrFun hh i₀
      have hval : emb ⟨j.val,by have := j.isLt;omega⟩=
          emb ⟨j'.val,by have := j'.isLt;omega⟩ := by
        change a x-emb _=a x-emb _ at he
        linarith
      apply Fin.ext
      exact congrArg (fun a:Fin S.card↦a.val) (emb.injective hval)
    have hmap : ∀j∈(Finset.univ:Finset (Fin (k+1))),f j∈plusLabels F x := by
      intro j _
      let j' : Fin S.card := ⟨j.val,by have := j.isLt;omega⟩
      have hs : emb j'∈S := S.orderEmbOfFin_mem _ _
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hs
      have hle : emb j'≤emb med := emb.monotone (by
        change j.val ≤ k
        have:=j.isLt
        omega)
      apply Finset.mem_image.mpr
      refine ⟨y,hy,?_⟩
      funext i
      rw [huniq i]
      change max (a x-a y) 0=a x-emb j'
      rw [he,max_eq_left (sub_nonneg.mpr (by rwa [hxm]))]
    simpa using Finset.card_le_card_of_injOn f hmap hf.injOn
  have hminus : S.card-k≤(minusLabels F x).card := by
    let f : Fin (S.card-k) → (ι→ℝ) :=
      fun j↦fun _↦emb ⟨k+j.val,by have:=j.isLt;omega⟩-a x
    have hf : Function.Injective f := by
      intro j j' hh
      have he := congrFun hh i₀
      have hval : emb ⟨k+j.val,by have:=j.isLt;omega⟩=
          emb ⟨k+j'.val,by have:=j'.isLt;omega⟩ := by
        change emb _-a x=emb _-a x at he
        linarith
      have hh' := congrArg (fun a:Fin S.card↦a.val) (emb.injective hval)
      change k+j.val=k+j'.val at hh'
      apply Fin.ext
      omega
    have hmap : ∀j∈(Finset.univ:Finset (Fin (S.card-k))),f j∈minusLabels F x := by
      intro j _
      let j' : Fin S.card := ⟨k+j.val,by have:=j.isLt;omega⟩
      have hs : emb j'∈S := S.orderEmbOfFin_mem _ _
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hs
      have hle : emb med≤emb j' := emb.monotone (by
        change k≤k+j.val
        omega)
      apply Finset.mem_image.mpr
      refine ⟨y,hy,?_⟩
      funext i
      rw [huniq i]
      change max (a y-a x) 0=emb j'-a x
      rw [he,max_eq_left (sub_nonneg.mpr (by rwa [hxm]))]
    simpa using Finset.card_le_card_of_injOn f hmap hf.injOn
  have h₁ : F.card≤2*(plusLabels F x).card := by
    rw [←hSc]
    unfold k at hplus
    omega
  have h₂ : F.card≤2*(minusLabels F x).card := by
    rw [←hSc]
    unfold k at hminus
    omega
  have hp := log_nat_le hF.card_pos h₁
  have hn := log_nat_le hF.card_pos h₂
  rw [log_nat_mul 2 _ (by decide) (plus_nonempty hF x).card_pos] at hp
  rw [log_nat_mul 2 _ (by decide) (minus_nonempty hF x).card_pos] at hn
  refine ⟨x,hx,?_⟩
  unfold localLog lp lm lnCard
  norm_num at hp hn
  linarith

end
end Erdos539Sharp
