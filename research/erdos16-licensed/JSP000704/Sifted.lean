/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000704.Romanoff
public import JSP000704.BrunSieve
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Licensed finite residue and pair-sieve interface

Adapted from haoruilee/jsp-000704-lean at ea1ba3311843322db540d2aba40043a5561d8115.
Only the residue and one- and two-shift lemmas are retained. The two-shift upper
bound is exposed unchanged. A one-shift upper wrapper is added using the same
CRT hypotheses and the upper projection of brun_sieve_bounds. Original authorship
and Apache-2.0 licence retained.
-/

@[expose] public section

open Filter Finset Real
open scoped BigOperators Nat Topology

namespace JSP000704

open scoped Classical

/-! ### Elementary residue-class counting and Chinese Remainder Theorem -/

private lemma card_Ioc_modEq_zero (a b D : ℕ) (_hab : a ≤ b) (hD : 0 < D) :
    ((Finset.Ioc a b).filter (fun m => m % D = 0)).card = b / D - a / D := by
  have heq : (Finset.Ioc a b).filter (fun m => m % D = 0) =
      (Finset.Ioc (a / D) (b / D)).image (fun q => q * D) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ham, hmb⟩, hmod⟩
      refine ⟨m / D, ⟨?_, ?_⟩, ?_⟩
      · have h1 := Nat.div_add_mod m D
        rw [hmod, add_zero] at h1
        have h2 := Nat.div_add_mod a D
        have h3 := Nat.mod_lt a hD
        by_contra hle; push Not at hle
        have hmul : m / D * D ≤ a / D * D := Nat.mul_le_mul_right D hle
        rw [Nat.mul_comm D (m / D)] at h1
        rw [Nat.mul_comm D (a / D)] at h2
        omega
      · exact Nat.div_le_div_right hmb
      · have h1 := Nat.div_add_mod m D; rw [Nat.mul_comm] at h1; omega
    · rintro ⟨q, ⟨haq, hqb⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left q D⟩
      · have h2 := Nat.div_add_mod a D
        have h3 := Nat.mod_lt a hD
        have hmul : (a / D + 1) * D ≤ q * D := Nat.mul_le_mul_right D haq
        rw [Nat.add_mul, one_mul] at hmul
        rw [Nat.mul_comm D (a / D)] at h2
        omega
      · exact (Nat.le_div_iff_mul_le hD).mp hqb
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hD h),
    Nat.card_Ioc]

private lemma card_Ioc_modEq_sub_le (a b D c : ℕ) (hab : a ≤ b) (hD : 0 < D) :
    |(((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
      ((Finset.Ioc a b).card : ℝ) / (D : ℝ)| ≤ 1 := by
  set r := c % D
  have hr : r < D := Nat.mod_lt c hD
  have hshift : ((Finset.Ioc a b).filter (fun m => m % D = r)).card =
      ((Finset.Ioc (a + (D - r)) (b + (D - r))).filter (fun m => m % D = 0)).card := by
    refine Finset.card_bij (fun m _ => m + (D - r)) ?_ ?_ ?_
    · intro m hm
      have ⟨hIoc, hmod⟩ := Finset.mem_filter.mp hm
      have ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hIoc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_mod, hmod]
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : D - r < D), show r + (D - r) = D by omega, Nat.mod_self]
    · intro m₁ _ m₂ _ h; omega
    · intro m hm
      have ⟨hIoc, hmod⟩ := Finset.mem_filter.mp hm
      have ⟨ham, hmb⟩ := Finset.mem_Ioc.mp hIoc
      refine ⟨m - (D - r), Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      have heq : (m - (D - r)) + (D - r) = m := by omega
      have h1 := congrArg (· % D) heq
      rw [Nat.add_mod, hmod] at h1
      have hlt : (m - (D - r)) % D < D := Nat.mod_lt _ hD
      by_cases hr0 : r = 0
      · rw [hr0] at h1 ⊢; simp at h1 ⊢; exact h1
      · rw [Nat.mod_eq_of_lt (by omega : D - r < D)] at h1
        by_contra hne
        have hsum_lt : (m - (D - r)) % D + (D - r) < 2 * D := by omega
        by_cases hltD : (m - (D - r)) % D + (D - r) < D
        · rw [Nat.mod_eq_of_lt hltD] at h1; omega
        · have : ((m - (D - r)) % D + (D - r)) % D = (m - (D - r)) % D + (D - r) - D := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at h1; omega
  rw [hshift, card_Ioc_modEq_zero _ _ D (by omega) hD, Nat.card_Ioc]
  have hle_div : a / D ≤ b / D := Nat.div_le_div_right hab
  have hle_div' : (a + (D - r)) / D ≤ (b + (D - r)) / D := Nat.div_le_div_right (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  set A := a + (D - r)
  set B := b + (D - r)
  have hA1 : (A : ℝ) - (D : ℝ) < ((A / D : ℕ) : ℝ) * (D : ℝ) := by
    have : A < (A / D + 1) * D := by
      have := Nat.div_add_mod A D; have := Nat.mod_lt A hD; nlinarith
    have : (A : ℝ) < (((A / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast this
    linarith
  have hA2 : ((A / D : ℕ) : ℝ) * (D : ℝ) ≤ (A : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self A D
  have hB1 : (B : ℝ) - (D : ℝ) < ((B / D : ℕ) : ℝ) * (D : ℝ) := by
    have : B < (B / D + 1) * D := by
      have := Nat.div_add_mod B D; have := Nat.mod_lt B hD; nlinarith
    have : (B : ℝ) < (((B / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast this
    linarith
  have hB2 : ((B / D : ℕ) : ℝ) * (D : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self B D
  have hBA : (B : ℝ) - (A : ℝ) = ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab]; dsimp only [A, B]; push_cast; ring
  have hsub_cast : ((B / D - A / D : ℕ) : ℝ) = ((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ) :=
    Nat.cast_sub hle_div'
  rw [hsub_cast, abs_le]
  constructor
  · have hmul : ((b - a : ℕ) : ℝ) - (D : ℝ) < (((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ)) * (D : ℝ) := by
      linarith
    have hdiv := (div_lt_iff₀ hD_pos).mpr hmul
    have hsimp : (((b - a : ℕ) : ℝ) - (D : ℝ)) / (D : ℝ) = ((b - a : ℕ) : ℝ) / (D : ℝ) - 1 := by
      field_simp [hD_pos.ne']
    linarith
  · have hmul : (((B / D : ℕ) : ℝ) - ((A / D : ℕ) : ℝ)) * (D : ℝ) < ((b - a : ℕ) : ℝ) + (D : ℝ) := by
      linarith
    have hdiv := (lt_div_iff₀ hD_pos).mpr hmul
    have hsimp : (((b - a : ℕ) : ℝ) + (D : ℝ)) / (D : ℝ) = ((b - a : ℕ) : ℝ) / (D : ℝ) + 1 := by
      field_simp [hD_pos.ne']
    linarith

/-- CRT counting over a finite set of distinct primes. -/
private lemma card_range_crt_primes (s : Finset ℕ) (hpr : ∀ p ∈ s, p.Prime)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ s, R p ⊆ Finset.range p) :
    ((Finset.range (∏ p ∈ s, p)).filter (fun c => ∀ p ∈ s, c % p ∈ R p)).card =
      ∏ p ∈ s, (R p).card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert p t hpt ih =>
    have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p t)
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
    have hRt : ∀ q ∈ t, R q ⊆ Finset.range q := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hRp : R p ⊆ Finset.range p := hR p (Finset.mem_insert_self p t)
    set Dt := ∏ q ∈ t, q
    have hDt_pos : 0 < Dt := Finset.prod_pos fun q hq => (ht_pr q hq).pos
    have hcop : Nat.Coprime p Dt := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : q.Prime := ht_pr q hq
      have hne : p ≠ q := fun h => hpt (h ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← ih ht_pr hRt]
    set Ct := (Finset.range Dt).filter (fun c => ∀ q ∈ t, c % q ∈ R q)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ => (c % p, c % Dt)) ?_ ?_ ?_
    · intro c hc
      have hpred := (Finset.mem_filter.mp hc).2
      refine Finset.mem_product.mpr ⟨hpred p (Finset.mem_insert_self p t),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hDt_pos), fun q hq => ?_⟩⟩
      have hdvd : q ∣ Dt := Finset.dvd_prod_of_mem _ hq
      rw [Nat.mod_mod_of_dvd c hdvd]
      exact hpred q (Finset.mem_insert_of_mem hq)
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ < p * Dt := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
      have h2 : c₂ < p * Dt := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
      have hp_eq : c₁ ≡ c₂ [MOD p] := congrArg Prod.fst heq
      have ht_eq : c₁ ≡ c₂ [MOD Dt] := congrArg Prod.snd heq
      have hmul_eq : c₁ ≡ c₂ [MOD p * Dt] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, ht_eq⟩
      change c₁ % (p * Dt) = c₂ % (p * Dt) at hmul_eq
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmul_eq
    · intro ⟨a, b⟩ hab
      have ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have ha_lt : a < p := Finset.mem_range.mp (hRp ha)
      have hb_lt : b < Dt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hb_pred := (Finset.mem_filter.mp hb).2
      let crt := Nat.chineseRemainder hcop a b
      have hcp : crt.val % p = a := by
        have := crt.property.1; change crt.val % p = a % p at this
        rwa [Nat.mod_eq_of_lt ha_lt] at this
      have hct : crt.val % Dt = b := by
        have := crt.property.2; change crt.val % Dt = b % Dt at this
        rwa [Nat.mod_eq_of_lt hb_lt] at this
      refine ⟨crt.val % (p * Dt), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp_pr.pos hDt_pos)), ?_⟩, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right q Dt), hcp]; exact ha
        · have hdvd : q ∣ Dt := Finset.dvd_prod_of_mem _ hqt
          rw [Nat.mod_mod_of_dvd _ (dvd_trans hdvd (dvd_mul_left Dt p)),
            ← Nat.mod_mod_of_dvd crt.val hdvd, hct]
          exact hb_pred q hqt
      · ext
        · dsimp only; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p Dt), hcp]
        · dsimp only; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Dt p), hct]

/-- Unified CRT discrepancy bound for any forbidden residue-class assignment on distinct primes. -/
private lemma card_Ioc_crt_sub_le (a b : ℕ) (hab : a ≤ b) (s : Finset ℕ)
    (hpr : ∀ p ∈ s, p.Prime) (R : ℕ → Finset ℕ) (hR : ∀ p ∈ s, R p ⊆ Finset.range p) :
    |(((Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p)).card : ℝ) -
      ((Finset.Ioc a b).card : ℝ) * (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ))| ≤
    ∏ p ∈ s, ((R p).card : ℝ) := by
  set D := ∏ p ∈ s, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hD_rpos : (0 : ℝ) < (D : ℝ) := by positivity
  set C := (Finset.range D).filter (fun c => ∀ p ∈ s, c % p ∈ R p)
  have hC_card : C.card = ∏ p ∈ s, (R p).card := card_range_crt_primes s hpr R hR
  have hpart : (Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p) =
      C.biUnion (fun c => (Finset.Ioc a b).filter (fun m => m % D = c)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_biUnion, C, Finset.mem_range]
    constructor
    · rintro ⟨hm, hpred⟩
      refine ⟨m % D, ⟨Nat.mod_lt m hD_pos, fun p hp => ?_⟩, hm, rfl⟩
      rw [Nat.mod_mod_of_dvd m (Finset.dvd_prod_of_mem _ hp)]
      exact hpred p hp
    · rintro ⟨c, ⟨_, hpred⟩, hm, hmod⟩
      refine ⟨hm, fun p hp => ?_⟩
      have hdvd : p ∣ D := Finset.dvd_prod_of_mem _ hp
      have := hpred p hp
      rwa [← Nat.mod_mod_of_dvd m hdvd, hmod]
  have hdisj : Set.PairwiseDisjoint (C : Set ℕ)
      (fun c => (Finset.Ioc a b).filter (fun m => m % D = c)) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun m h1 h2 => hne ?_
    rw [← (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hsum_card : (((Finset.Ioc a b).filter (fun m => ∀ p ∈ s, m % p ∈ R p)).card : ℝ) =
      ∑ c ∈ C, (((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)]
  have hprod_eq : (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ)) = (C.card : ℝ) / (D : ℝ) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hC_card]
  rw [hsum_card, hprod_eq]
  have hmain_eq : ((Finset.Ioc a b).card : ℝ) * ((C.card : ℝ) / (D : ℝ)) =
      ∑ _c ∈ C, ((Finset.Ioc a b).card : ℝ) / (D : ℝ) := by
    simp; ring
  rw [hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ C, ((((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
          ((Finset.Ioc a b).card : ℝ) / (D : ℝ))|
      ≤ ∑ c ∈ C, |(((Finset.Ioc a b).filter (fun m => m % D = c % D)).card : ℝ) -
          ((Finset.Ioc a b).card : ℝ) / (D : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ C, (1 : ℝ) := Finset.sum_le_sum fun c _ => card_Ioc_modEq_sub_le a b D c hab hD_pos
    _ = (C.card : ℝ) := by simp
    _ = ∏ p ∈ s, ((R p).card : ℝ) := by rw [hC_card, Nat.cast_prod]

/-! ### Key sieve applications: 1D lower bound and 2D upper bound on `Ioc (N/2) N` -/

private lemma modEq_two_pow_iff_dvd {p k₁ k₂ : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (h12 : k₁ < k₂) :
    (2 ^ k₁) % p = (2 ^ k₂) % p ↔ p ∣ 2 ^ (k₂ - k₁) - 1 := by
  have hle : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) h12.le
  have hsub : 2 ^ k₂ - 2 ^ k₁ = 2 ^ k₁ * (2 ^ (k₂ - k₁) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le h12.le]
  have hcop : Nat.Coprime p (2 ^ k₁) := by
    refine Nat.Coprime.pow_right k₁ ?_
    exact (Nat.coprime_primes hp Nat.prime_two).mpr hodd
  have hmod_iff : (2 ^ k₁) % p = (2 ^ k₂) % p ↔ p ∣ 2 ^ k₂ - 2 ^ k₁ := by
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      have h1 : 2 ^ k₁ ≡ 2 ^ k₂ [MOD p] := h
      exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hle).mp h1)
    · intro h
      exact (Nat.modEq_iff_dvd' hle).mpr (Nat.modEq_zero_iff_dvd.mp h)
  rw [hmod_iff, hsub]
  exact hcop.dvd_mul_left

private lemma card_sifted_1d_lower {W z b N k : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hk_lt : 2 ^ k ≤ N / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    ((N - N / 2 : ℕ) : ℝ) * V₁ * (1 - err) - rem ≤
      (((Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) := by
  intro P V₁ err rem
  have hcardA : (Finset.Ioc (N / 2) N).card = N - N / 2 := Nat.card_Ioc _ _
  have hrem : ∀ s : Finset ℕ, s ⊆ P →
      |(((Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k)).card : ℝ) -
        ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ s, ((1 : ℕ) : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, ((1 : ℕ) : ℝ) := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
    let R (p : ℕ) : Finset ℕ := {(2 ^ k) % p}
    have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp => by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
    have hfilt : (Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k) =
        (Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
      ext m
      simp only [Finset.mem_filter, R, Finset.mem_singleton]
      refine and_congr_right fun hm => ?_
      have hle : 2 ^ k ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      constructor
      · intro hdvd p hp
        have hp_dvd : p ∣ m - 2 ^ k := dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
        exact ((Nat.modEq_iff_dvd' hle).mpr hp_dvd).symm
      · intro hall
        refine Finset.prod_primes_dvd (m - 2 ^ k) (fun p hp => (hpr p hp).prime) fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hall p hp).symm
    rw [hfilt]
    simpa [R] using card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
  have hbrun := (brun_sieve_bounds (A := Finset.Ioc (N / 2) N) (f := fun m => m - 2 ^ k)
    (ν := fun _ => 1) hW_log hWz hb (fun _ _ => by norm_num) hrem hη_small).2
  simpa [P, V₁, err, rem, hcardA] using hbrun

theorem card_sifted_1d_upper {W z b N k : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (hk_lt : 2 ^ k ≤ N / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    (((Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m - 2 ^ k)).card : ℝ) ≤
      ((N - N / 2 : ℕ) : ℝ) * V₁ * (1 + err) + rem := by
  intro P V₁ err rem
  have hcardA : (Finset.Ioc (N / 2) N).card = N - N / 2 := Nat.card_Ioc _ _
  have hrem : ∀ s : Finset ℕ, s ⊆ P →
      |(((Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k)).card : ℝ) -
        ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ s, ((1 : ℕ) : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, ((1 : ℕ) : ℝ) := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
    let R (p : ℕ) : Finset ℕ := {(2 ^ k) % p}
    have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp => by
      intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
    have hfilt : (Finset.Ioc (N / 2) N).filter (fun m => (∏ p ∈ s, p) ∣ m - 2 ^ k) =
        (Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
      ext m
      simp only [Finset.mem_filter, R, Finset.mem_singleton]
      refine and_congr_right fun hm => ?_
      have hle : 2 ^ k ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      constructor
      · intro hdvd p hp
        have hp_dvd : p ∣ m - 2 ^ k := dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
        exact ((Nat.modEq_iff_dvd' hle).mpr hp_dvd).symm
      · intro hall
        refine Finset.prod_primes_dvd (m - 2 ^ k) (fun p hp => (hpr p hp).prime) fun p hp => ?_
        exact (Nat.modEq_iff_dvd' hle).mp (hall p hp).symm
    rw [hfilt]
    simpa [R] using card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
  have hbrun := (brun_sieve_bounds (A := Finset.Ioc (N / 2) N) (f := fun m => m - 2 ^ k)
    (ν := fun _ => 1) hW_log hWz hb (fun _ _ => by norm_num) hrem hη_small).1
  simpa [P, V₁, err, rem, hcardA] using hbrun

theorem card_sifted_2d_upper {W z b N k₁ k₂ : ℕ}
    (hW_log : 40 ≤ Real.log (W : ℝ)) (hWz : W ≤ z) (hb : 12 ≤ b)
    (hη_small : 4 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 / 2)
    (h12 : k₁ < k₂) (hk₂_le : 2 ^ k₂ ≤ N / 2) :
    let P := (Finset.Ioc W z).filter Nat.Prime
    let V₁ : ℝ := ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))
    let err : ℝ := 8 * Real.exp 8 * (2 : ℝ) ^ (-(b : ℤ))
    let rem : ℝ := ((z : ℝ) + 1) * (z : ℝ) ^ (8 * b + 16)
    (((Finset.Ioc (N / 2) N).filter (fun m =>
        (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₁) ∧ (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₂))).card : ℝ) ≤
      ((N - N / 2 : ℕ) : ℝ) * V₁ ^ 2 *
        (∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
        (1 + err) + rem := by
  intro P V₁ err rem
  have hW_ge4 : 4 ≤ W := by
    have h4 : (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have hW_pos : (0 : ℝ) < (W : ℝ) := by
      rcases eq_or_ne W 0 with rfl | h0
      · simp at hW_log; linarith
      · positivity
    exact_mod_cast h4.trans ((Real.le_log_iff_exp_le hW_pos).mp hW_log)
  let ν (p : ℕ) : ℕ := if p ∣ 2 ^ (k₂ - k₁) - 1 then 1 else 2
  have hν_le : ∀ p ∈ P, ν p ≤ 2 := fun p _ => by dsimp only [ν]; split_ifs <;> norm_num
  have hcardA : (Finset.Ioc (N / 2) N).card = N - N / 2 := Nat.card_Ioc _ _
  have hrem : ∀ s : Finset ℕ, s ⊆ P →
      |(((Finset.Ioc (N / 2) N).filter (fun m =>
          (∏ p ∈ s, p) ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂))).card : ℝ) -
        ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ s, (ν p : ℝ) / (p : ℝ))| ≤
      ∏ p ∈ s, (ν p : ℝ) := by
    intro s hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hs hp)).2
    let R (p : ℕ) : Finset ℕ := {(2 ^ k₁) % p, (2 ^ k₂) % p}
    have hR : ∀ p ∈ s, R p ⊆ Finset.range p := fun p hp => by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr (Nat.mod_lt _ (hpr p hp).pos)
    have hR_card : ∀ p ∈ s, (R p).card = ν p := fun p hp => by
      have hp_mem := Finset.mem_filter.mp (hs hp)
      have hp_gt : W < p := (Finset.mem_Ioc.mp hp_mem.1).1
      have hodd : p ≠ 2 := by omega
      dsimp only [R, ν]
      by_cases hdiv : p ∣ 2 ^ (k₂ - k₁) - 1
      · rw [ite_eq_left hdiv, (modEq_two_pow_iff_dvd hp_mem.2 hodd h12).mpr hdiv]; simp
      · rw [ite_eq_right hdiv, Finset.card_pair]
        intro heq; exact hdiv ((modEq_two_pow_iff_dvd hp_mem.2 hodd h12).mp heq)
    have hfilt : (Finset.Ioc (N / 2) N).filter (fun m =>
          (∏ p ∈ s, p) ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂)) =
        (Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ s, m % p ∈ R p) := by
      ext m
      simp only [Finset.mem_filter, R, Finset.mem_insert, Finset.mem_singleton]
      refine and_congr_right fun hm => ?_
      have hle2 : 2 ^ k₂ ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hle1 : 2 ^ k₁ ≤ m := (Nat.pow_le_pow_right (by norm_num) h12.le).trans hle2
      constructor
      · intro hdvd p hp
        have hp_dvd : p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂) :=
          dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd
        rcases (hpr p hp).dvd_mul.mp hp_dvd with h1 | h2
        · exact Or.inl ((Nat.modEq_iff_dvd' hle1).mpr h1).symm
        · exact Or.inr ((Nat.modEq_iff_dvd' hle2).mpr h2).symm
      · intro hall
        refine Finset.prod_primes_dvd ((m - 2 ^ k₁) * (m - 2 ^ k₂))
          (fun p hp => (hpr p hp).prime) fun p hp => ?_
        rcases hall p hp with h1 | h2
        · exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' hle1).mp h1.symm) _
        · exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' hle2).mp h2.symm) _
    rw [hfilt]
    have hcrt := card_Ioc_crt_sub_le (N / 2) N (Nat.div_le_self N 2) s hpr R hR
    have heq1 : (∏ p ∈ s, ((R p).card : ℝ) / (p : ℝ)) = ∏ p ∈ s, (ν p : ℝ) / (p : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [hR_card p hp]
    have heq2 : (∏ p ∈ s, ((R p).card : ℝ)) = ∏ p ∈ s, (ν p : ℝ) :=
      Finset.prod_congr rfl fun p hp => by rw [hR_card p hp]
    rwa [heq1, heq2] at hcrt
  have hfilt_eq : (Finset.Ioc (N / 2) N).filter (fun m =>
        (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₁) ∧ (∀ p ∈ P, ¬ p ∣ m - 2 ^ k₂)) =
      (Finset.Ioc (N / 2) N).filter (fun m =>
        ∀ p ∈ P, ¬ p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂)) := by
    ext m; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro ⟨h1, h2⟩ p hp hdiv
      rcases (Finset.mem_filter.mp hp).2.dvd_mul.mp hdiv with hd1 | hd2
      · exact h1 p hp hd1
      · exact h2 p hp hd2
    · intro hall
      exact ⟨fun p hp h1 => hall p hp (dvd_mul_of_dvd_left h1 _),
             fun p hp h2 => hall p hp (dvd_mul_of_dvd_right h2 _)⟩
  have hbrun := (brun_sieve_bounds (A := Finset.Ioc (N / 2) N)
    (f := fun m => (m - 2 ^ k₁) * (m - 2 ^ k₂)) (ν := ν)
    hW_log hWz hb hν_le hrem hη_small).1
  rw [hfilt_eq]
  have hV_le : ∏ p ∈ P, (1 - (ν p : ℝ) / (p : ℝ)) ≤
      V₁ ^ 2 * ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hV1_sq : V₁ ^ 2 = ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ^ 2 := by
      dsimp only [V₁]; rw [Finset.prod_pow]
    have hprod_rhs : V₁ ^ 2 *
        ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) ^ 2 *
          (if p ∣ 2 ^ (k₂ - k₁) - 1 then 1 + (1 : ℝ) / ((p : ℝ) - 1) else 1) := by
      rw [hV1_sq, Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [hprod_rhs]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
      have hν2 : (ν p : ℝ) ≤ 2 := by exact_mod_cast hν_le p hp
      have : (ν p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp_gt : W < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      dsimp only [ν]
      split_ifs with hdiv
      · push_cast
        have heq : (1 - (1 : ℝ) / (p : ℝ)) ^ 2 * (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
            1 - (1 : ℝ) / (p : ℝ) := by field_simp [hp0, hp1]; ring
        linarith
      · push_cast
        have hsq_nn : 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
        have heq : (1 - (1 : ℝ) / (p : ℝ)) ^ 2 * 1 =
            1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by ring
        linarith
  have h1err_nn : 0 ≤ 1 + err := by dsimp only [err]; positivity
  calc (((Finset.Ioc (N / 2) N).filter (fun m => ∀ p ∈ P, ¬ p ∣ (m - 2 ^ k₁) * (m - 2 ^ k₂))).card : ℝ)
      ≤ ((Finset.Ioc (N / 2) N).card : ℝ) * (∏ p ∈ P, (1 - (ν p : ℝ) / (p : ℝ))) * (1 + err) + rem := hbrun
    _ ≤ ((N - N / 2 : ℕ) : ℝ) *
          (V₁ ^ 2 * ∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
          (1 + err) + rem := by
        rw [hcardA]; gcongr
    _ = ((N - N / 2 : ℕ) : ℝ) * V₁ ^ 2 *
          (∏ p ∈ P.filter (fun p => p ∣ 2 ^ (k₂ - k₁) - 1), (1 + (1 : ℝ) / ((p : ℝ) - 1))) *
          (1 + err) + rem := by ring

/-! ### Dyadic positive-proportion theorem via Cauchy–Schwarz -/

end JSP000704
