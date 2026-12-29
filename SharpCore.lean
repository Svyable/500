/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
New local-projection proof for the logarithmic cofactor scale.
The separately attributed prior PFR and number-theoretic bridge enter only at the endpoint.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp

noncomputable section
open scoped BigOperators Classical

variable {ι κ α β : Type}

def pdiff (x y : ι → ℝ) : ι → ℝ := fun i ↦ max (x i - y i) 0

def posDiff (F : Finset (ι → ℝ)) : Finset (ι → ℝ) :=
  (F ×ˢ F).image fun p ↦ pdiff p.1 p.2

def plusLabels (F : Finset (ι → ℝ)) (x : ι → ℝ) : Finset (ι → ℝ) :=
  F.image (pdiff x)

def minusLabels (F : Finset (ι → ℝ)) (x : ι → ℝ) : Finset (ι → ℝ) :=
  F.image fun y ↦ pdiff y x

def lnCard {α : Type} (F : Finset α) : ℝ :=
  Real.log (F.card : ℝ)

def lp (F : Finset (ι → ℝ)) (x : ι → ℝ) : ℝ := lnCard (plusLabels F x)
def lm (F : Finset (ι → ℝ)) (x : ι → ℝ) : ℝ := lnCard (minusLabels F x)
def localLog (F : Finset (ι → ℝ)) (x : ι → ℝ) : ℝ := (lp F x + lm F x) / 2

def L (n : ℕ) : ℕ := Nat.log 2 n + 1
def Z (n : ℕ) : ℝ := 16 * (L n : ℝ)
def R (n : ℕ) : ℝ := Real.log (Z n)

lemma L_pos (n : ℕ) : 0 < L n := Nat.succ_pos _
lemma L_mono : Monotone L := fun _ _ h ↦ Nat.add_le_add_right (Nat.log_mono_right h) 1
lemma Z_pos (n : ℕ) : 0 < Z n := by
  unfold Z
  exact mul_pos (by norm_num) (by exact_mod_cast L_pos n)
lemma R_nonneg (n : ℕ) : 0 ≤ R n := by
  unfold R
  apply Real.log_nonneg
  unfold Z
  have h : (1 : ℝ) ≤ L n := by exact_mod_cast L_pos n
  linarith
lemma R_mono : Monotone R := by
  intro a b h
  apply Real.log_le_log (Z_pos a)
  unfold Z
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast L_mono h) (by norm_num)

lemma card_pos_real {S : Finset α} (h : S.Nonempty) : (0 : ℝ) < S.card := by
  exact_mod_cast h.card_pos

lemma lnCard_nonneg {S : Finset α} (h : S.Nonempty) : 0 ≤ lnCard S := by
  unfold lnCard
  apply Real.log_nonneg
  exact_mod_cast h.card_pos

lemma lnCard_le_of_card_le {S : Finset α} {T : Finset β}
    (hS : S.Nonempty) (h : S.card ≤ T.card) : lnCard S ≤ lnCard T := by
  apply Real.log_le_log (card_pos_real hS)
  exact_mod_cast h

lemma lnCard_mono {S T : Finset α} (hS : S.Nonempty) (h : S ⊆ T) :
    lnCard S ≤ lnCard T :=
  lnCard_le_of_card_le hS (Finset.card_le_card h)

lemma log_nat_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

lemma log_two_mul (n : ℕ) (hn : 0 < n) :
    Real.log ((2*n : ℕ) : ℝ) = Real.log 2 + Real.log (n:ℝ) := by
  push_cast
  exact Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')

lemma log_nat_pow (a : ℕ) (ha : 0 < a) (k : ℕ) :
    Real.log ((a^k : ℕ) : ℝ) = (k:ℝ) * Real.log (a:ℝ) := by
  push_cast
  exact Real.log_pow _ _

lemma log_nat_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Real.log ((a*b : ℕ) : ℝ) = Real.log (a:ℝ) + Real.log (b:ℝ) := by
  push_cast
  exact Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')

lemma log_prod_finset {η : Type} (s : Finset η) (f : η → ℕ)
    (h : ∀ i ∈ s, 0 < f i) :
    Real.log ((∏ i∈s, f i : ℕ) : ℝ) = ∑ i∈s, Real.log (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpos : 0 < ∏ j ∈ s, f j := Finset.prod_pos (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_nat_mul _ _ (h i (Finset.mem_insert_self _ _)) hpos]
    exact congrArg (fun t : ℝ ↦ Real.log (f i : ℝ) + t)
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma L_log_bounds {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n:ℝ) ∧
    Real.log (n:ℝ) < (L n : ℝ) * Real.log 2 := by
  have hlow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhigh : n < 2 ^ L n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  constructor
  · have h := log_nat_le (by positivity : 0 < 2 ^ Nat.log 2 n) hlow
    rwa [log_nat_pow 2 (by decide)] at h
  · have h := Real.log_lt_log (by exact_mod_cast hn)
      (by exact_mod_cast hhigh : (n:ℝ) < (2 ^ L n:ℕ))
    rwa [log_nat_pow 2 (by decide)] at h

lemma R_eq (n : ℕ) : R n = 4 * Real.log 2 + Real.log (L n : ℝ) := by
  unfold R Z
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (L_pos n).ne')]
  have h : (16:ℝ) = 2 ^ (4:ℕ) := by norm_num
  rw [h, Real.log_pow]
  norm_num

lemma logL_nonneg (n : ℕ) : 0 ≤ Real.log (L n : ℝ) :=
  Real.log_nonneg (by exact_mod_cast L_pos n)

lemma R_ge_log2 (n : ℕ) : Real.log 2 ≤ R n := by
  rw [R_eq]
  have h := logL_nonneg n
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

lemma pdiff_sub_swap (x y : ι → ℝ) : pdiff x y - pdiff y x = x - y := by
  funext i
  change max (x i-y i) 0 - max (y i-x i) 0 = x i-y i
  rcases le_total (y i) (x i) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

lemma plus_nonempty {F : Finset (ι→ℝ)} (hF : F.Nonempty) (x) :
    (plusLabels F x).Nonempty := hF.image _
lemma minus_nonempty {F : Finset (ι→ℝ)} (hF : F.Nonempty) (x) :
    (minusLabels F x).Nonempty := hF.image _
lemma pd_nonempty {F : Finset (ι→ℝ)} (hF : F.Nonempty) : (posDiff F).Nonempty := by
  obtain ⟨x,hx⟩ := hF
  exact ⟨pdiff x x, Finset.mem_image.mpr ⟨(x,x),Finset.mem_product.mpr ⟨hx,hx⟩,rfl⟩⟩

lemma plus_card_le {F : Finset (ι→ℝ)} (x) : (plusLabels F x).card ≤ F.card :=
  Finset.card_image_le
lemma minus_card_le {F : Finset (ι→ℝ)} (x) : (minusLabels F x).card ≤ F.card :=
  Finset.card_image_le

lemma local_product_card (F : Finset (ι→ℝ)) (x : ι→ℝ) :
    F.card ≤ (plusLabels F x).card * (minusLabels F x).card := by
  let f : (ι→ℝ) → (ι→ℝ) × (ι→ℝ) := fun y ↦ (pdiff x y,pdiff y x)
  have hf : Function.Injective f := by
    intro y z h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change pdiff x y = pdiff x z at h₁
    change pdiff y x = pdiff z x at h₂
    have hsub : x-y=x-z := by
      rw [← pdiff_sub_swap x y, ← pdiff_sub_swap x z,h₁,h₂]
    funext i
    have hh := congrFun hsub i
    change x i-y i=x i-z i at hh
    linarith
  have hm : ∀ y ∈ F, f y ∈ plusLabels F x ×ˢ minusLabels F x := by
    intro y hy
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨y,hy,rfl⟩,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
  simpa using Finset.card_le_card_of_injOn f hm hf.injOn

lemma elementary_local {F : Finset (ι→ℝ)} (hF : F.Nonempty) (x) :
    lnCard F / 2 ≤ localLog F x := by
  have hp := plus_nonempty hF x
  have hm := minus_nonempty hF x
  have h := log_nat_le hF.card_pos (local_product_card F x)
  rw [log_nat_mul _ _ hp.card_pos hm.card_pos] at h
  simp only [localLog,lp,lm,lnCard]
  linarith

lemma lp_mono {F G : Finset (ι→ℝ)} (hF : F.Nonempty) (h : F⊆G) (x) :
    lp F x ≤ lp G x := lnCard_mono (plus_nonempty hF x) (Finset.image_subset_image h)
lemma lm_mono {F G : Finset (ι→ℝ)} (hF : F.Nonempty) (h : F⊆G) (x) :
    lm F x ≤ lm G x := lnCard_mono (minus_nonempty hF x) (Finset.image_subset_image h)
lemma localLog_mono {F G : Finset (ι→ℝ)} (hF : F.Nonempty) (h : F⊆G) (x) :
    localLog F x ≤ localLog G x := by
  unfold localLog
  linarith [lp_mono hF h x,lm_mono hF h x]

lemma local_le_posDiff {F : Finset (ι→ℝ)} (hx : x∈F) :
    localLog F x ≤ lnCard (posDiff F) := by
  have hF : F.Nonempty := ⟨x,hx⟩
  have hp : plusLabels F x ⊆ posDiff F := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have hm : minusLabels F x ⊆ posDiff F := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_product.mpr ⟨hy,hx⟩,rfl⟩
  unfold localLog lp lm
  linarith [lnCard_mono (plus_nonempty hF x) hp, lnCard_mono (minus_nonempty hF x) hm]

-- Exact finite pigeonhole, retaining the size factor rather than a rounded quotient.
lemma large_fiber (S : Finset α) (T : Finset β) (hS : S.Nonempty)
    (f : α→β) (hf : ∀ x∈S,f x∈T) :
    ∃ y∈T, (S.filter fun x↦f x=y).Nonempty ∧
      S.card ≤ T.card * (S.filter fun x↦f x=y).card := by
  classical
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    exact ⟨f x,hf x hx⟩
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image (fun y↦(S.filter fun x↦f x=y).card) hT
  have hcard : S.card ≤ T.card * (S.filter fun x↦f x=y).card := by
    calc
      S.card = ∑ z∈T,(S.filter fun x↦f x=z).card := Finset.card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _z∈T,(S.filter fun x↦f x=y).card :=
        Finset.sum_le_sum fun z hz↦hmax z hz
      _ = _ := by simp
  refine ⟨y,hy,Finset.card_pos.mp ?_,hcard⟩
  by_contra h
  have hz : (S.filter fun x↦f x=y).card=0 := by omega
  rw [hz,mul_zero] at hcard
  exact hS.card_pos.not_ge hcard

lemma sum_fiber_card_le (S : Finset α) (T : Finset β) (f : α→β) :
    (∑ y∈T,(S.filter fun x↦f x=y).card) ≤ S.card := by
  classical
  let U := T ∪ S.image f
  have hU : S.card = ∑ y∈U,(S.filter fun x↦f x=y).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx↦Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  rw [hU]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (by
    intro i hi hnot; exact Nat.zero_le _)

lemma large_fibers_card_le (S : Finset α) (T : Finset β) (hS : S.Nonempty)
    (f : α→β) (c : ℕ)
    (h : ∀ y∈T,S.card ≤ c*(S.filter fun x↦f x=y).card) : T.card ≤ c := by
  have hs : T.card*S.card ≤ c*S.card := by
    calc
      T.card*S.card = ∑ _y∈T,S.card := by simp
      _ ≤ ∑ y∈T,c*(S.filter fun x↦f x=y).card := Finset.sum_le_sum h
      _ = c*∑ y∈T,(S.filter fun x↦f x=y).card := by rw [Finset.mul_sum]
      _ ≤ c*S.card := Nat.mul_le_mul_left _ (sum_fiber_card_le S T f)
  exact Nat.le_of_mul_le_mul_right hs hS.card_pos

-- Local counts are unchanged by a bijective renumbering of coordinates.
def renumber (e : κ ≃ ι) (x : ι→ℝ) : κ→ℝ := x ∘ e

lemma renumber_injective (e : κ ≃ ι) : Function.Injective (renumber e) := by
  intro x y h
  funext i
  simpa [renumber] using congrFun h (e.symm i)

lemma labels_renumber (e : κ≃ι) (F : Finset (ι→ℝ)) (x) :
    plusLabels (F.image (renumber e)) (renumber e x) =
      (plusLabels F x).image (renumber e) ∧
    minusLabels (F.image (renumber e)) (renumber e x) =
      (minusLabels F x).image (renumber e) := by
  constructor <;> simp only [plusLabels,minusLabels,Finset.image_image] <;> rfl

lemma local_renumber (e : κ≃ι) (F : Finset (ι→ℝ)) (x) :
    lp (F.image (renumber e)) (renumber e x) = lp F x ∧
    lm (F.image (renumber e)) (renumber e x) = lm F x := by
  obtain ⟨hp,hm⟩ := labels_renumber e F x
  constructor
  · simp only [lp,lnCard,hp,Finset.card_image_of_injective _ (renumber_injective e)]
  · simp only [lm,lnCard,hm,Finset.card_image_of_injective _ (renumber_injective e)]

lemma local_neg (F : Finset (ι→ℝ)) (x : ι→ℝ) :
    lp (F.image Neg.neg) (-x) = lm F x := by
  unfold lp lm lnCard plusLabels minusLabels
  simp only [Finset.image_image]
  have h : (fun y : ι→ℝ ↦ pdiff (-x) (-y)) = (fun y ↦ pdiff y x) := by
    funext y i
    unfold pdiff
    change max (-x i - -y i) 0 = max (y i-x i) 0
    congr 1
    ring
  simp only [Function.comp_def]
  rw [h]

end
end Erdos539Sharp
