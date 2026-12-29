/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
Modified by Sven Hardy Benson with AI assistance. See README for changes.
SPDX-License-Identifier: Apache-2.0
Low-dimensional original projection from a compressed downset.
-/
module
public import SharpReflection
public import SharpAsymptotic
public import Mathlib.Data.Finset.Powerset

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp

noncomputable section
open scoped Classical BigOperators Pointwise
local instance (priority := 10000) reductionZDecEq (I:Type) : DecidableEq (I→ℤ) := Classical.decEq _
variable {ι:Type} [Fintype ι]

def supportZ (x:ZVec ι) : Finset ι := Finset.univ.filter fun i↦x i≠0

lemma mem_supportZ {x:ZVec ι} {i:ι} : i∈supportZ x ↔ x i≠0 := by
  simp [supportZ]

def decSubset (x:ZVec ι) (S:Finset ι) : ZVec ι :=
  fun i↦x i-if i∈S then 1 else 0

lemma decSubset_mem (G:Finset (ZVec ι)) (hdown:∀i,DownAt G i)
    {x:ZVec ι} (hx:x∈G) (S:Finset ι) (hS:S⊆supportZ x) :
    decSubset x S∈G := by
  induction S using Finset.induction_on with
  | empty =>
    have heq : decSubset x ∅=x := by funext i; simp [decSubset]
    rwa [heq]
  | @insert i S hi ih =>
    have hsub : S⊆supportZ x := fun j hj↦hS (Finset.mem_insert_of_mem hj)
    have hprev := ih hsub
    have hs : i∈supportZ x := hS (Finset.mem_insert_self _ _)
    have hpos : 0<x i := lt_of_le_of_ne ((hdown i).1 x hx) (mem_supportZ.mp hs).symm
    have heval : decSubset x S i=x i := by simp [decSubset,hi]
    have hnew := (hdown i).2 (decSubset x S) hprev (x i-1)
      (by omega) (by rw [heval];omega)
    have heq : decSubset x (insert i S)=putCoord i (x i-1) (decSubset x S) := by
      funext j
      by_cases hj:j=i
      · subst j;simp [decSubset,putCoord]
      · simp [decSubset,putCoord,hj]
    rwa [←heq] at hnew

-- The componentwise ceil-half decoder is implemented by its parity identity.
lemma support_count (G:Finset (ZVec ι)) (hdown:∀i,DownAt G i) :
    (∑ x∈G,2^(supportZ x).card)≤(G+G).card := by
  let S := G.sigma fun x↦(supportZ x).powerset
  let f : (Σ _ : ZVec ι, Finset ι) → ZVec ι :=
    fun p↦p.1+decSubset p.1 p.2
  have hf : Function.Injective f := by
    intro a b h
    have hx : a.1=b.1 := by
      funext i
      have hh := congrFun h i
      change a.1 i+(a.1 i-if i∈a.2 then 1 else 0)=
        b.1 i+(b.1 i-if i∈b.2 then 1 else 0) at hh
      by_cases ha:i∈a.2 <;> by_cases hb:i∈b.2 <;>
        simp [ha,hb] at hh <;> omega
    have ht : a.2=b.2 := by
      ext i
      have hh := congrFun h i
      change a.1 i+(a.1 i-if i∈a.2 then 1 else 0)=
        b.1 i+(b.1 i-if i∈b.2 then 1 else 0) at hh
      rw [hx] at hh
      by_cases ha:i∈a.2 <;> by_cases hb:i∈b.2 <;>
        simp [ha,hb] at hh ⊢
      omega
    cases a
    cases b
    simp only at hx ht
    subst_vars
    rfl
  have hm : ∀ p∈S,f p∈G+G := by
    intro p hp
    obtain ⟨hx,hS⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_add.mpr ⟨p.1,hx,decSubset p.1 p.2,
      decSubset_mem G hdown hx p.2 (Finset.mem_powerset.mp hS),rfl⟩
  have hc := Finset.card_le_card_of_injOn f hm hf.injOn
  simpa [S,Finset.card_sigma,Finset.card_powerset] using hc

def goodSupport (G:Finset (ZVec ι)) (K:ℝ) : Finset (ZVec ι) :=
  G.filter fun x↦(2:ℝ)^(supportZ x).card≤2*K

lemma goodSupport_large (G:Finset (ZVec ι)) (hdown:∀i,DownAt G i)
    {K:ℝ} (hK:0<K) (hSum:((G+G).card:ℝ)≤K*G.card) :
    G.card≤2*(goodSupport G K).card := by
  let B := G\goodSupport G K
  have hsub : B⊆G := Finset.sdiff_subset
  have hbad : ∀x∈B,2*K≤(2:ℝ)^(supportZ x).card := by
    intro x hx
    apply le_of_lt
    by_contra! h
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hx).1,h⟩)
  have h₁ : (∑ _x∈B,2*K)≤∑ x∈B,(2:ℝ)^(supportZ x).card :=
    Finset.sum_le_sum hbad
  have h₂ : (∑ x∈B,(2:ℝ)^(supportZ x).card)≤
      ∑ x∈G,(2:ℝ)^(supportZ x).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _↦by positivity)
  have h₃ : (∑ x∈G,(2:ℝ)^(supportZ x).card)≤((G+G).card:ℝ) := by
    exact_mod_cast support_count G hdown
  have h := h₁.trans (h₂.trans (h₃.trans hSum))
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  have hcard : (2:ℝ)*B.card≤G.card := by
    apply (mul_le_mul_iff_right₀ hK).mp
    nlinarith
  have hBcard : B.card=G.card-(goodSupport G K).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hBcard2 : B.card+(goodSupport G K).card=G.card := by
    have hle : (goodSupport G K).card≤G.card :=
      Finset.card_le_card (show goodSupport G K⊆G from Finset.filter_subset _ _)
    omega
  exact_mod_cast (show (G.card:ℝ)≤2*(goodSupport G K).card by
    have hh : (B.card:ℝ)+(goodSupport G K).card=G.card := by exact_mod_cast hBcard2
    linarith)

lemma support_add_subset (x y:ZVec ι) :
    supportZ (x+y)⊆supportZ x∪supportZ y := by
  intro i hi
  by_contra h
  have hx : x i=0 := by
    by_contra hx
    exact h (Finset.mem_union_left _ (mem_supportZ.mpr hx))
  have hy : y i=0 := by
    by_contra hy
    exact h (Finset.mem_union_right _ (mem_supportZ.mpr hy))
  exact (mem_supportZ.mp hi) (by simp [hx,hy])

lemma good_support_log {G:Finset (ZVec ι)} {K:ℝ} (hK:0<K)
    {x:ZVec ι} (hx:x∈goodSupport G K) :
    ((supportZ x).card:ℝ)≤1+Real.log K/Real.log 2 := by
  have h := Real.log_le_log (show 0<(2:ℝ)^(supportZ x).card by positivity)
    (Finset.mem_filter.mp hx).2
  rw [Real.log_pow,Real.log_mul (by norm_num) hK.ne'] at h
  apply (mul_le_mul_iff_left₀ log2_pos).mp
  -- Move the 1 outside the quotient explicitly.
  have hh : (1+Real.log K/Real.log 2)*Real.log 2=Real.log 2+Real.log K := by
    field_simp [log2_pos.ne']
  rw [hh]
  exact h

/-- Direct projection reduction. It does not claim a small affine rank subset. -/
theorem support_projection (F:Finset (ZVec ι)) (hF:F.Nonempty)
    {K:ℝ} (hK:1≤K) (hDiff:((intDiff F).card:ℝ)≤K*F.card) :
    ∃ I:Finset ι,
      (I.card:ℝ)≤1+Real.log K/Real.log 2 ∧
      (F.card:ℝ)≤16*K^3*(F.image (mask I)).card := by
  obtain ⟨G,hGc,hGsum,hGproj,hdown⟩ := exists_downset F
  have hGn : G.Nonempty := Finset.card_pos.mp (by rw [hGc];exact hF.card_pos)
  have hKp : 0<K := by linarith
  have hSum : ((G+G).card:ℝ)≤K*G.card := by
    rw [hGc]
    exact (by exact_mod_cast hGsum : ((G+G).card:ℝ)≤(intDiff F).card).trans hDiff
  let H := goodSupport G K
  have hHg : H⊆G := Finset.filter_subset _ _
  have hhalf : G.card≤2*H.card := goodSupport_large G hdown hKp hSum
  have hH : H.Nonempty := Finset.card_pos.mp (by
    have := hGn.card_pos
    by_contra h;omega)
  obtain ⟨z,hz,hS,hSsize⟩ := large_fiber (H×ˢH) (G+G) (hH.product hH)
    (fun p:ZVec ι×ZVec ι↦p.1+p.2) (by
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
      exact Finset.mem_add.mpr ⟨p.1,hHg h₁,p.2,hHg h₂,rfl⟩)
  let S := (H×ˢH).filter fun p↦p.1+p.2=z
  let X := S.image Prod.fst
  let I := supportZ z
  have hXS : X.card=S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have hh := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    rw [he] at hh
    exact Prod.ext he (add_left_cancel hh)
  have hsubX : ∀ x∈X, supportZ x∈I.powerset := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpH,hz'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxH,hyH⟩ := Finset.mem_product.mp hpH
    apply Finset.mem_powerset.mpr
    intro i hi
    apply mem_supportZ.mpr
    rw [←hz']
    change p.1 i + p.2 i ≠ 0
    have hx := mem_supportZ.mp hi
    exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ((hdown i).1 p.1 (hHg hxH)) hx.symm) ((hdown i).1 p.2 (hHg hyH)))
  obtain ⟨J,_,hne,hcount⟩ := large_fiber X I.powerset (hS.image _) supportZ hsubX
  let _ : DecidablePred (fun x : ZVec ι => supportZ x = J) := fun _ => Classical.propDecidable _
  let Y := X.filter fun x => supportZ x = J
  have hxH' : ∀x∈X,x∈H := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hY : Y⊆G.image (mask J) := by
    intro x hx
    obtain ⟨hxX,he⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_image.mpr ⟨x,hHg (hxH' x hxX),?_⟩
    funext i
    by_cases hi:i∈J
    · simp [mask,hi]
    · have hz0 : x i=0 := by
        by_contra hc
        exact hi (he ▸ mem_supportZ.mpr hc)
      simp [mask,hi,hz0]
  obtain ⟨w,hw⟩ := hne
  obtain ⟨hwX,hwJ⟩ := Finset.mem_filter.mp hw
  refine ⟨J,hwJ ▸ good_support_log hKp (hxH' w hwX),?_⟩
  obtain ⟨p,hp⟩ := hS
  obtain ⟨hpH,hzp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hxH,hyH⟩ := Finset.mem_product.mp hpH
  have hIcard : I.card≤(supportZ p.1).card+(supportZ p.2).card := by
    unfold I
    rw [←hzp]
    exact (Finset.card_le_card (support_add_subset p.1 p.2)).trans
      (Finset.card_union_le _ _)
  have hpow : (2:ℝ)^I.card ≤ (2*K)*(2*K) := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hIcard).trans ?_
    rw [pow_add]
    exact mul_le_mul (Finset.mem_filter.mp hxH).2 (Finset.mem_filter.mp hyH).2
      (by positivity) (by positivity)
  have hrep : (G.card:ℝ)≤4*K*S.card := by
    have h₁ : (G.card:ℝ)≤2*H.card := by exact_mod_cast hhalf
    have h₂ : (H.card:ℝ)^2≤((G+G).card:ℝ)*S.card := by
      exact_mod_cast (show H.card^2≤(G+G).card*S.card by
        simpa [S,pow_two] using hSsize)
    have h₃ := mul_le_mul_of_nonneg_right hSum (show 0≤(S.card:ℝ) by positivity)
    have h₄ : (G.card:ℝ)^2≤4*(H.card:ℝ)^2 := by
      nlinarith [mul_nonneg (show 0≤2*(H.card:ℝ)-(G.card:ℝ) by linarith)
        (show 0≤2*(H.card:ℝ)+(G.card:ℝ) by positivity)]
    have h₅ : (G.card:ℝ)^2≤4*K*G.card*S.card := by
      nlinarith [h₂,h₃,h₄]
    apply (mul_le_mul_iff_right₀ (card_pos_real hGn)).mp
    nlinarith
  have hYF := (Finset.card_le_card hY).trans (hGproj J)
  rw [hXS,Finset.card_powerset] at hcount
  have hcard : (S.card:ℝ) ≤ (2:ℝ)^I.card * (F.image (mask J)).card := by
    exact_mod_cast hcount.trans (Nat.mul_le_mul_left _ hYF)
  rw [hGc] at hrep
  calc
    _ ≤ 4*K*S.card := hrep
    _ ≤ 4*K*((2*K)*(2*K)*(F.image (mask J)).card) :=
      mul_le_mul_of_nonneg_left (hcard.trans (mul_le_mul_of_nonneg_right hpow (by positivity))) (by positivity)
    _ = _ := by ring

#print axioms support_projection
end
end Erdos539Sharp
