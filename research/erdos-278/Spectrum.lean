/-
Copyright 2026 The Formal Conjectures Authors.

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
-- Periodic density lemmas excerpted from AItoBit/erdos278-palomar,
-- CongruenceCovering.lean, 64243d09d74a91c470567346fb9f09afe1c8c508.
import Mathlib

open Filter Topology
namespace CongruenceCovering

variable {ι : Type*} [Fintype ι]

/-- `x` is covered by the system of congruences `x ≡ a i (mod n i)`. -/
def Covered (n : ι → ℕ) (a : ι → ℤ) (x : ℤ) : Prop := ∃ i, x ≡ a i [ZMOD n i]

open Classical in
/-- Number of covered integers in `{0, …, L-1}`. -/
noncomputable def coverCount (L : ℕ) (n : ι → ℕ) (a : ι → ℤ) : ℕ :=
  ((Finset.range L).filter (fun x : ℕ => Covered n a x)).card

open Classical in
/-- A set `s ⊆ ℕ` has natural density `δ`. -/
def HasNatDensity (s : Set ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter (· ∈ s)).card : ℝ) / N) atTop (𝓝 δ)

/-! ### Densities of periodic sets -/

omit [Fintype ι] in
lemma count_mul_period (s : Set ℕ) [DecidablePred (· ∈ s)] {L : ℕ} (hper : ∀ x, x + L ∈ s ↔ x ∈ s) :
    ∀ m : ℕ, Nat.count (· ∈ s) (m * L) = m * Nat.count (· ∈ s) L := by
  classical
  have hshift : ∀ m x, m * L + x ∈ s ↔ x ∈ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [show (m + 1) * L + x = (m * L + x) + L by ring, hper, ih]
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, Nat.count_add, ih, add_mul, one_mul]
    congr 1
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun x _ => hshift m x

omit [Fintype ι] in
open Classical in
theorem hasNatDensity_of_periodic (s : Set ℕ) {L : ℕ} (hL : 0 < L)
    (hper : ∀ x, x + L ∈ s ↔ x ∈ s) :
    HasNatDensity s ((((Finset.range L).filter (· ∈ s)).card : ℝ) / L) := by
  classical
  have hshift : ∀ m x, m * L + x ∈ s ↔ x ∈ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro x
      rw [show (m + 1) * L + x = (m * L + x) + L by ring, hper, ih]
  set c : ℕ := Nat.count (· ∈ s) L with hc
  have hcL : ((Finset.range L).filter (· ∈ s)).card = c := by
    rw [hc, Nat.count_eq_card_filter_range]
  rw [hcL]
  unfold HasNatDensity
  have hbounds : ∀ N : ℕ, (N / L) * c ≤ ((Finset.range N).filter (· ∈ s)).card ∧
      ((Finset.range N).filter (· ∈ s)).card ≤ (N / L) * c + L := by
    intro N
    have hN : N = N / L * L + N % L := (Nat.div_add_mod' N L).symm
    have hr := Nat.count_le (fun k => N / L * L + k ∈ s) (n := N % L)
    have hmod := Nat.mod_lt N hL
    have key : Nat.count (· ∈ s) N =
        N / L * c + Nat.count (fun k => N / L * L + k ∈ s) (N % L) := by
      conv_lhs => rw [hN]
      rw [Nat.count_add, count_mul_period s hper]
    rw [← Nat.count_eq_card_filter_range, key]
    constructor <;> omega
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hc0 : (0 : ℝ) ≤ c := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => (c : ℝ) / L - c / N)
    (h := fun N : ℕ => (c : ℝ) / L + L / N)
  · simpa using (tendsto_const_nhds (x := (c : ℝ) / L)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
  · simpa using (tendsto_const_nhds (x := (c : ℝ) / L)).add
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨h1, -⟩ := hbounds N
    set X := ((Finset.range N).filter (· ∈ s)).card
    have hq : (N : ℝ) / L - 1 ≤ ((N / L : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := N) hL
      have : (N : ℝ) < (N / L : ℕ) * L + L := by exact_mod_cast h
      rw [div_sub_one hL'.ne', div_le_iff₀ hL']
      linarith
    have h1' : ((N / L : ℕ) : ℝ) * c ≤ X := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right hq hc0
    show (c : ℝ) / L - c / N ≤ X / N
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
    have : (c : ℝ) / L * N = N / L * c := by ring
    rw [this]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨-, h2⟩ := hbounds N
    set X := ((Finset.range N).filter (· ∈ s)).card
    have hq : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / L := Nat.cast_div_le
    have h2' : (X : ℝ) ≤ ((N / L : ℕ) : ℝ) * c + L := by exact_mod_cast h2
    have h3 := mul_le_mul_of_nonneg_right hq hc0
    show (X : ℝ) / N ≤ c / L + L / N
    rw [div_le_iff₀ hN']
    have : ((c : ℝ) / L + L / N) * N = N / L * c + L := by field_simp
    rw [this]
    linarith

theorem hasNatDensity_covered {L : ℕ} (hL : 0 < L) (n : ι → ℕ) (hn : ∀ i, n i ∣ L)
    (a : ι → ℤ) :
    HasNatDensity {x : ℕ | Covered n a x} ((coverCount L n a : ℝ) / L) := by
  classical
  have hper : ∀ x : ℕ, x + L ∈ {x : ℕ | Covered n a x} ↔ x ∈ {x : ℕ | Covered n a x} := by
    intro x
    show Covered n a ((x + L : ℕ) : ℤ) ↔ Covered n a ((x : ℕ) : ℤ)
    simp only [Covered]
    refine exists_congr fun i => ?_
    have : ((x + L : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD n i] := by
      rw [Int.modEq_iff_dvd]; push_cast; simpa using Int.natCast_dvd_natCast.2 (hn i)
    exact ⟨fun h => this.symm.trans h, fun h => this.trans h⟩
  have hcount : coverCount L n a =
      ((Finset.range L).filter (· ∈ {x : ℕ | Covered n a x})).card := by
    unfold coverCount
    exact congrArg Finset.card (Finset.filter_congr fun x _ => Iff.rfl)
  rw [hcount]
  exact hasNatDensity_of_periodic {x : ℕ | Covered n a x} hL hper

end CongruenceCovering

#check Finset.prod_add
#check Fintype.prod_sum
#check Finset.prod_ite_zero
#check Polynomial.coeff_sum
#check Polynomial.coeff_X_pow
#check Finset.prod_ite
#check Finset.prod_filter
#check Finset.card_filter_add_card_filter_not
#check Polynomial.le_natDegree_of_ne_zero
