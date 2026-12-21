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

omit [Fintype ι] in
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

namespace Erdos278
open CongruenceCovering Polynomial Finset
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] (n : ι → ℕ)

def liftResidues (a : ∀ i, Fin (n i)) : ι → ℤ := fun i => (a i).val

/-- One local sum per modulus. Each summand tests whether that residue misses S. -/
def misses (S : Finset ℕ) (m : ℕ) (r : Fin m) : ℤ[X] :=
  if ∀ x ∈ S, ¬ (x : ℤ) ≡ (r.val : ℤ) [ZMOD m] then 1 else 0

/-- Subset formula. The only residue loops are over one modulus at a time. -/
def spectrum (L : ℕ) : ℤ[X] :=
  ∑ S ∈ (range L).powerset,
    (∏ i, ∑ r : Fin (n i), misses S (n i) r) *
      (1 - X) ^ S.card * X ^ ((range L) \ S).card

lemma avoid (S : Finset ℕ) (a : ∀ i, Fin (n i)) :
    (∏ i, misses S (n i) (a i)) =
      if ∀ x ∈ S, ¬ Covered n (liftResidues n a) x then 1 else 0 := by
  unfold misses
  rw [Fintype.prod_boole]
  simp only [Covered, liftResidues, not_exists]
  congr 1
  exact propext ⟨fun h x hx i => h i x hx, fun h i x hx => h x hx i⟩

lemma single (L : ℕ) (a : ∀ i, Fin (n i)) :
    (∑ S ∈ (range L).powerset, (∏ i, misses S (n i) (a i)) *
      (1 - X) ^ S.card * X ^ ((range L) \ S).card) =
    X ^ coverCount L n (liftResidues n a) := by
  let p := fun x : ℕ => Covered n (liftResidues n a) x
  let f := fun x => if ¬ p x then (1 - X : ℤ[X]) else 0
  calc
    _ = ∏ x ∈ range L, (f x + X) := by
      rw [Finset.prod_add f (fun _ => X)]
      refine sum_congr rfl fun S _ => ?_
      rw [avoid]
      change (if ∀ x ∈ S, ¬ p x then (1 : ℤ[X]) else 0) * _ * _ = _
      unfold f
      rw [Finset.prod_ite_zero, prod_const, prod_const]
      split <;> simp
    _ = ∏ x ∈ range L, (if p x then X else 1) := by
      refine prod_congr rfl fun x _ => ?_
      by_cases h : p x <;> simp [f, h]
    _ = _ := by rw [← prod_filter, prod_const]; rfl

theorem spectrum_eq (L : ℕ) :
    spectrum n L = ∑ a : ∀ i, Fin (n i), (X : ℤ[X]) ^ coverCount L n (liftResidues n a) := by
  unfold spectrum
  simp_rw [Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => single n L a

theorem histogram (L k : ℕ) :
    (spectrum n L).coeff k =
      ((univ.filter (fun a : ∀ i, Fin (n i) => k = coverCount L n (liftResidues n a))).card : ℤ) := by
  rw [spectrum_eq, finsetSum_coeff]
  simp only [coeff_X_pow, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma occurs (L k : ℕ) :
    (spectrum n L).coeff k ≠ 0 ↔ ∃ a : ∀ i, Fin (n i), k = coverCount L n (liftResidues n a) := by
  rw [histogram, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
  simp [Finset.Nonempty]

omit [Fintype ι] in
lemma normalize (hn : ∀ i, 0 < n i) (L : ℕ) (b : ι → ℤ) :
    ∃ a : ∀ i, Fin (n i), coverCount L n b = coverCount L n (liftResidues n a) := by
  have hp (i : ι) : (0 : ℤ) < n i := by exact_mod_cast hn i
  let a : ∀ i, Fin (n i) := fun i =>
    ⟨(b i % (n i : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (b i) (hp i)
      have := hn i
      omega⟩
  have ha (i : ι) : b i ≡ liftResidues n a i [ZMOD n i] := by
    change b i % (n i : ℤ) = ((b i % (n i : ℤ)).toNat : ℤ) % (n i : ℤ)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (hp i).ne'), Int.emod_emod]
  refine ⟨a, congrArg Finset.card (filter_congr ?_)⟩
  intro x _
  exact exists_congr fun i => ⟨fun h => h.trans (ha i), fun h => h.trans (ha i).symm⟩

theorem greatest (hn : ∀ i, 0 < n i) {L : ℕ} (hL : 0 < L) (hd : ∀ i, n i ∣ L) :
    IsGreatest {δ : ℝ | ∃ a : ι → ℤ, HasNatDensity {x : ℕ | Covered n a x} δ}
      ((spectrum n L).natDegree / (L : ℝ)) := by
  have bound (b : ι → ℤ) : (spectrum n L).coeff (coverCount L n b) ≠ 0 :=
    (occurs n L _).2 (normalize n hn L b)
  have hp : spectrum n L ≠ 0 := by
    intro h
    exact bound 0 (by rw [h, coeff_zero])
  obtain ⟨a, ha⟩ := (occurs n L (spectrum n L).natDegree).1
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp)
  constructor
  · refine ⟨liftResidues n a, ?_⟩
    rw [ha]
    exact hasNatDensity_covered hL n hd _
  · rintro δ ⟨b, hb⟩
    have he : δ = (coverCount L n b : ℝ) / L :=
      tendsto_nhds_unique hb (hasNatDensity_covered hL n hd b)
    rw [he]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast le_natDegree_of_ne_zero (bound b)) (by positivity)

def erdos_278.parts.i.answer (A : Finset ℕ) : ℝ :=
  let L := (univ : Finset ↥A).lcm Subtype.val
  ((spectrum (fun n : ↥A => n.val) L).natDegree : ℝ) / L

theorem erdos_278.parts.i (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      HasNatDensity {x : ℕ | Covered (fun n : ↥A => n.val) a x} δ}
      (erdos_278.parts.i.answer A) := by
  apply greatest (fun n : ↥A => n.val) (fun i => hA i i.property)
    (L := (univ : Finset ↥A).lcm Subtype.val)
  · apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (hA i i.property).ne' hi
  · exact fun i => Finset.dvd_lcm (mem_univ i)

#print axioms histogram
#print axioms erdos_278.parts.i
end
end Erdos278

-- Re-check the client-facing statement with the answer unfolded.
example (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n) :
    let L := (Finset.univ : Finset ↥A).lcm Subtype.val
    IsGreatest {δ : ℝ | ∃ a : ↥A → ℤ,
      CongruenceCovering.HasNatDensity
        {x : ℕ | CongruenceCovering.Covered (fun n : ↥A => n.val) a x} δ}
      (((Erdos278.spectrum (fun n : ↥A => n.val) L).natDegree : ℝ) / L) :=
  Erdos278.erdos_278.parts.i A hA
