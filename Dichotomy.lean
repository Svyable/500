/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Thin
public import Mathlib.NumberTheory.Chebyshev

@[expose] public noncomputable section
open Nat Finset Filter
open scoped Classical Topology
namespace Escape

def Approx (A : Set ℕ) : Prop :=
  ∃ (t : ℕ) (a b : Fin t → ℕ) (S W : Set ℕ), (∀ i, 0 < b i) ∧ Sparse S ∧ Sparse W ∧
    ∀ n, avoids A n ∨ n ∈ S ↔ (∃ i, Ray (a i) (b i) n) ∨ n ∈ W

private lemma selected (A : Set ℕ) (J : ℕ) :
    count (· ∈ A) J ≤ ((Ico 1 J).filter (· ∈ A)).card + 1 := by
  rw [count_eq_card_filter_range]
  apply le_trans _ (card_insert_le 0 _)
  apply card_le_card
  intro n hn
  obtain ⟨hn,ha⟩ := mem_filter.mp hn
  rcases n.eq_zero_or_pos with rfl|hp
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,mem_range.mp hn⟩,ha⟩)

private lemma thinLoss {A : Set ℕ} (ha : Approx A) :
    ∃ d : ℕ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ((changes d X A).card:ℝ) < ε * X := by
  obtain ⟨t,a,b,S,W,hb,hs,hw,e⟩ := ha
  let d := ∏ i, b i
  refine ⟨d,Finset.prod_pos fun i _ => hb i,?_⟩
  intro ε hε
  have hpos : 0 < ε/9 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp hs).2 _ hpos)
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.mp hw).2 _ hpos)
  filter_upwards [eventually_ge_atTop (N+M+d+1)] with X hx
  let Y := 2*X+d+1
  let T := (range Y).filter (· ∈ S)
  let B := (range Y).filter (· ∈ W)
  have sub : changes d X A ⊆ B ∪ T.image (fun m => m-d) := by
    intro n hn
    obtain ⟨hn,ha',na⟩ := mem_filter.mp hn
    have hn' := (mem_Ioc.mp hn).2
    rcases (e n).mp (.inl ha') with ⟨i,j,hj⟩|hw'
    · obtain ⟨u,hu⟩ := (show b i ∣ d from Finset.dvd_prod_of_mem _ (mem_univ i))
      have hmem : Ray (a i) (b i) (n+d) := ⟨j+u,by rw [mul_add,← add_assoc,← hj,← hu]⟩
      have st := ((e (n+d)).mpr (.inl ⟨i,hmem⟩)).resolve_left na
      exact mem_union.mpr (.inr (mem_image.mpr ⟨n+d,mem_filter.mpr
        ⟨mem_range.mpr (by unfold Y; omega),st⟩,Nat.add_sub_cancel _ _⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by unfold Y; omega),hw'⟩))
  have ub : (changes d X A).card ≤ count (· ∈ W) Y + count (· ∈ S) Y := by
    rw [count_eq_card_filter_range,count_eq_card_filter_range]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h1 := (div_lt_iff₀ (by positivity : 0 < (Y:ℝ))).mp (hN Y (by unfold Y; omega))
  have h2 := (div_lt_iff₀ (by positivity : 0 < (Y:ℝ))).mp (hM Y (by unfold Y; omega))
  have hy : (Y:ℝ) ≤ 3*X := by exact_mod_cast (by unfold Y; omega : Y ≤ 3*X)
  have ub' : ((changes d X A).card:ℝ) ≤ (count (· ∈ W) Y:ℝ) + count (· ∈ S) Y := by exact_mod_cast ub
  nlinarith [mul_le_mul_of_nonneg_left hy hε.le]

theorem onlySparse (E : Energy) (ps : Supply) (A : Set ℕ) (ha : Approx A) : Sparse A := by
  obtain ⟨d,hd,hsmall⟩ := thinLoss ha
  obtain ⟨c,hc,H⟩ := masked E ps d hd
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact Eventually.of_forall fun n => hu.trans_le (by positivity)
  intro ε hε
  have ht : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually H,ht.eventually (hsmall (c*(ε/2)^2) (by positivity)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/ε)),
    eventually_gt_atTop 0] with J hj hj' he hJ
  rw [div_lt_iff₀ (by positivity)]
  by_contra! bad
  have hjb := (div_le_iff₀ hε).mp he
  have sz : ε/2 * (Nat.log 2 (2^J):ℝ) ≤
      (((Ico 1 (Nat.log 2 (2^J))).filter (· ∈ A)).card:ℝ) := by
    rw [Nat.log_pow (by decide : 1 < 2)]
    have hf : (count (· ∈ A) J:ℝ) ≤ (((Ico 1 J).filter (· ∈ A)).card:ℝ) + 1 :=
      by exact_mod_cast selected A J
    linarith
  exact (not_lt_of_ge (hj A (ε/2) (by positivity) sz)) hj'

private def filled (A : Set ℕ) : Set ℕ :=
  {n | Odd n ∧ ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k+p}

private lemma unionBound (A : Set ℕ) (X : ℕ) :
    count (· ∈ filled A) X ≤ count (· ∈ A) (Nat.log 2 X+1) * Nat.primeCounting X := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [count_eq_card_filter_range,count_eq_card_filter_range,count_eq_card_filter_range,
    ← card_product]
  apply le_trans _ (card_image_le (f := fun a : ℕ × ℕ => 2^a.1 + a.2))
  apply card_le_card
  intro n hn
  obtain ⟨hl,_,k,hk,p,hp,e⟩ := mem_filter.mp hn
  have hh := mem_range.mp hl
  exact mem_image.mpr ⟨(k,p),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by dsimp; omega))),hk⟩,
    mem_filter.mpr ⟨mem_range.mpr (by dsimp; exact Nat.lt_succ_of_le ((Nat.le_add_left p (2^k)).trans (e ▸ hh.le))),hp⟩⟩,e.symm⟩

private theorem sparseFilled (A : Set ℕ) (ha : Sparse A) : Sparse (filled A) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := Real.log 4 + 1
  have hb : 0 < B := by unfold B; positivity
  have ht : Tendsto (fun x : ℕ => Nat.log 2 x + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2^n)] with x hx
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hx).trans (Nat.le_succ _)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    exact Eventually.of_forall fun n => hu.trans_le (by positivity)
  intro ε hε
  let δ := ε * Real.log 2 / (2*B)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [ht.eventually ((tendsto_order.mp ha).2 δ hδ),
    tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le
      (by norm_num : (0:ℝ) < 1)),eventually_ge_atTop 2] with X hx hpi hx2
  let J := Nat.log 2 X
  have hX : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx2)
  have hj : 1 ≤ J := Nat.le_log_of_pow_le (by decide) (by simpa)
  have hle : ((J+1:ℕ):ℝ)*Real.log 2 ≤ 2 * Real.log X := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^J)
      (show (2:ℝ)^J ≤ X by exact_mod_cast Nat.pow_le_of_le_log (by omega : X ≠ 0) (le_refl J))
    rw [Real.log_pow] at hh
    have hu : (1:ℝ) ≤ J := by exact_mod_cast hj
    push_cast
    nlinarith
  rw [Nat.floor_natCast] at hpi
  have hcap : (count (· ∈ A) (J+1):ℝ) * B < ε * Real.log X := by
    have hA := (div_lt_iff₀ (by positivity : 0 < ((J+1:ℕ):ℝ))).mp hx
    unfold δ at hA
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hA
    nlinarith only [hA,mul_le_mul_of_nonneg_left hle hε.le]
  rw [div_lt_iff₀ hX]
  apply lt_of_le_of_lt (show (count (· ∈ filled A) X:ℝ) ≤
    (count (· ∈ A) (J+1):ℝ) * (X.primeCounting:ℝ) by exact_mod_cast unionBound A X)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpi (Nat.cast_nonneg _))
  rw [← mul_div_assoc,div_lt_iff₀ hl]
  change (count (· ∈ A) (J+1):ℝ) * (B * X) < _
  linarith only [mul_lt_mul_of_pos_right hcap hX]

theorem sparseApprox (A : Set ℕ) (ha : Sparse A) : Approx A := by
  refine ⟨1,fun _ => 1,fun _ => 2,filled A,∅,fun _ => Nat.zero_lt_two,sparseFilled A ha,?_,?_⟩
  · unfold Sparse
    simp [count_eq_card_filter_range]
  intro n
  have odd : Odd n ↔ Ray 1 2 n := by
    unfold Odd Ray
    simp only [add_comm 1]
  change (Odd n ∧ ¬ ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k+p) ∨
    (Odd n ∧ ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k+p) ↔ (∃ _ : Fin 1, Ray 1 2 n) ∨ False
  simp only [or_false, odd]
  simp only [exists_const]
  tauto

end Escape
