/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.Deps

/-!
# Erdős #106, axis-parallel case: lattice counting

Erdős #106 asks whether `n = k² + 1` squares with disjoint interiors in the unit
square always have total side length at most `k`. For squares with sides parallel
to the unit square this was proved by Baek, Koizumi and Ueoro
(arXiv:2411.07274, 2024). This file formalizes their lattice-counting argument
(Baek's presentation), in a form that needs no measure theory: the averaging over
shifts is done on a fine discrete grid of shifts.

Everything here is about the half-open boxes `[x, x + d) × [y, y + d)`; the
square-level interface lives in `SquarePacking.Square`.
-/

namespace Erdos106

open Finset

section Count

/-- The elements of `A` in the residue class `j` modulo `M`. -/
def resid (A : Finset ℤ) (M j : ℤ) : Finset ℤ := A.filter fun t => t % M = j

theorem sum_card_resid (A : Finset ℤ) {M : ℤ} (hM : 0 < M) :
    ∑ j ∈ Ico (0 : ℤ) M, (resid A M j).card = A.card := by
  rw [card_eq_sum_card_fiberwise (f := fun t => t % M) (t := Ico 0 M)]
  · rfl
  · intro t _
    simp only [coe_Ico, Set.mem_Ico]
    exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

theorem card_resid_le_one {L R M : ℤ} (hM : 0 < M) (h : R - L ≤ M) (j : ℤ) :
    (resid (Ico L R) M j).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [resid, mem_filter, mem_Ico] at ha hb
  have h1 := Int.emod_add_ediv_mul a M
  have h2 := Int.emod_add_ediv_mul b M
  rw [ha.2] at h1
  rw [hb.2] at h2
  have hq : a / M = b / M := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 : a / M + 1 ≤ b / M := hlt
      nlinarith
    · have h3 : b / M + 1 ≤ a / M := hlt
      nlinarith
  rw [hq] at h1
  linarith

theorem one_le_card_resid {L R M j : ℤ} (hM : 0 < M) (h : M ≤ R - L) (hj0 : 0 ≤ j)
    (hjM : j < M) : 1 ≤ (resid (Ico L R) M j).card := by
  apply card_pos.mpr
  refine ⟨L + (j - L) % M, ?_⟩
  simp only [resid, mem_filter, mem_Ico]
  have h0 := Int.emod_nonneg (j - L) hM.ne'
  have h1 := Int.emod_lt_of_pos (j - L) hM
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h2 := Int.emod_add_ediv_mul (j - L) M
  have : L + (j - L) % M = j + M * (-((j - L) / M)) := by linarith
  rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj0 hjM]

theorem card_resid_Ico_zero_le {M : ℤ} (hM : 0 < M) (k : ℕ) (j : ℤ) :
    (resid (Ico 0 (M * k)) M j).card ≤ k := by
  have : (resid (Ico 0 (M * k)) M j).card ≤ (Ico (0 : ℤ) k).card := by
    apply card_le_card_of_injOn (fun t => t / M)
    · intro t ht
      simp only [resid, coe_filter, mem_Ico, Set.mem_ofPred_eq, coe_Ico, Set.mem_Ico] at ht ⊢
      exact ⟨Int.ediv_nonneg ht.1.1 hM.le,
        Int.ediv_lt_of_lt_mul hM (by linarith [ht.1.2])⟩
    · intro a ha b hb hab
      simp only [resid, coe_filter, mem_Ico, Set.mem_ofPred_eq] at ha hb hab
      have h1 := Int.emod_add_ediv_mul a M
      have h2 := Int.emod_add_ediv_mul b M
      rw [ha.2, hab] at h1
      rw [hb.2] at h2
      linarith
  simpa using this

/-- If the residue classes are averaged, one of them is at least as rich as the mean. -/
theorem exists_rich_shift {n : ℕ} (A : Fin n → Finset ℤ) {M : ℕ} (hM : 0 < M) (N : ℕ)
    (h : M * N < ∑ i, (A i).card) :
    ∃ j ∈ Ico (0 : ℤ) M, N < ∑ i, (resid (A i) M j).card := by
  by_contra hcon
  push Not at hcon
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have key : ∑ i, (A i).card = ∑ j ∈ Ico (0 : ℤ) M, ∑ i, (resid (A i) M j).card := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (sum_card_resid (A i) hMz).symm
  have hle : ∑ j ∈ Ico (0 : ℤ) M, ∑ i, (resid (A i) M j).card ≤
      ∑ _j ∈ Ico (0 : ℤ) M, N := sum_le_sum hcon
  rw [sum_const, Int.card_Ico, smul_eq_mul] at hle
  simp only [sub_zero, Int.toNat_natCast] at hle
  omega

end Count

section Ceil

theorem floor_le_ceil_add_sub (a b : ℝ) : ⌊b⌋ ≤ ⌈a + b⌉ - ⌈a⌉ := by
  have h1 : (⌈a⌉ : ℝ) - 1 < a := by linarith [Int.ceil_lt_add_one a]
  have h2 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h3 : a + b ≤ ⌈a + b⌉ := Int.le_ceil _
  have : (⌈a⌉ : ℝ) + ⌊b⌋ - 1 < ⌈a + b⌉ := by linarith
  have : ⌈a⌉ + ⌊b⌋ - 1 < ⌈a + b⌉ := by exact_mod_cast this
  omega

theorem ceil_add_sub_le (a b : ℝ) : ⌈a + b⌉ - ⌈a⌉ ≤ ⌈b⌉ := by
  have := Int.ceil_add_le a b
  omega

end Ceil

/-- **Lattice counting, discrete form.** If at most `k² + 1` half-open axis-parallel
boxes `[x, x + d) × [y, y + d)` lie in `[0,1]²` and are pairwise disjoint, then
their side lengths sum to at most `k`. -/
theorem axis_core (k n : ℕ) (hk : 1 ≤ k) (hn : n ≤ k ^ 2 + 1) (x y d : Fin n → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i + d i ≤ 1)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i + d i ≤ 1)
    (hdisj : ∀ i j, i ≠ j → ∀ a b : ℝ, x i ≤ a → a < x i + d i → y i ≤ b → b < y i + d i →
        x j ≤ a → a < x j + d j → y j ≤ b → b < y j + d j → False) :
    ∑ i, d i ≤ k := by
  by_contra hcon
  push Not at hcon
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set S := ∑ i, d i with hS
  have hgap : 0 < (k : ℝ) * S - (k * k : ℕ) := by
    push_cast
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (n : ℝ) < M * ((k : ℝ) * S - (k * k : ℕ)) := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((n : ℝ) / ((k : ℝ) * S - (k * k : ℕ)))
    exact ⟨M, by rwa [div_lt_iff₀ hgap] at hM⟩
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      simp only [Nat.cast_zero, zero_mul] at hM
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMz : (0 : ℤ) < M := by exact_mod_cast hMpos
  set K : ℝ := ((M * k : ℕ) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; push_cast; positivity
  -- the count of lattice abscissae met by each side
  have hcard : ∀ u : Fin n → ℝ,
      M * (k * k) < ∑ i, (Ico ⌈K * u i⌉ ⌈K * (u i + d i)⌉).card := by
    intro u
    have hi : ∀ i, K * d i - 1 ≤ ((Ico ⌈K * u i⌉ ⌈K * (u i + d i)⌉).card : ℝ) := by
      intro i
      rw [Int.card_Ico]
      have h1 := floor_le_ceil_add_sub (K * u i) (K * d i)
      rw [show K * u i + K * d i = K * (u i + d i) by ring] at h1
      have h2 : K * d i - 1 < (⌊K * d i⌋ : ℝ) := by linarith [Int.lt_floor_add_one (K * d i)]
      have h3 : ((⌈K * (u i + d i)⌉ - ⌈K * u i⌉ : ℤ) : ℝ) ≤
          (((⌈K * (u i + d i)⌉ - ⌈K * u i⌉).toNat : ℕ) : ℝ) := by
        have := Int.self_le_toNat (⌈K * (u i + d i)⌉ - ⌈K * u i⌉)
        exact_mod_cast this
      have h4 : (⌊K * d i⌋ : ℝ) ≤ ((⌈K * (u i + d i)⌉ - ⌈K * u i⌉ : ℤ) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hsum := sum_le_sum fun i (_ : i ∈ univ) => hi i
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← hS] at hsum
    have hKS : K * S = M * (k * S) := by rw [hK]; push_cast; ring
    have hreal : ((M * (k * k) : ℕ) : ℝ) <
        ((∑ i, (Ico ⌈K * u i⌉ ⌈K * (u i + d i)⌉).card : ℕ) : ℝ) := by
      push_cast at hM ⊢
      nlinarith
    exact_mod_cast hreal
  obtain ⟨j, hj, hpj⟩ := exists_rich_shift (fun i => Ico ⌈K * x i⌉ ⌈K * (x i + d i)⌉)
    hMpos (k * k) (hcard x)
  obtain ⟨j', hj', hqj⟩ := exists_rich_shift (fun i => Ico ⌈K * y i⌉ ⌈K * (y i + d i)⌉)
    hMpos (k * k) (hcard y)
  simp only [mem_Ico] at hj hj'
  set p : Fin n → ℕ := fun i => (resid (Ico ⌈K * x i⌉ ⌈K * (x i + d i)⌉) M j).card with hp
  set q : Fin n → ℕ := fun i => (resid (Ico ⌈K * y i⌉ ⌈K * (y i + d i)⌉) M j').card with hq
  -- each box pays at least `p + q - 1` lattice points
  have hpq : ∀ i, p i + q i ≤ p i * q i + 1 := by
    intro i
    by_cases hdk : (k : ℝ) * d i ≤ 1
    · have hKd : K * d i ≤ M := by
        rw [hK]; push_cast
        nlinarith
      have hc : ⌈K * d i⌉ ≤ M := Int.ceil_le.mpr (by exact_mod_cast hKd)
      have hx := ceil_add_sub_le (K * x i) (K * d i)
      have hy := ceil_add_sub_le (K * y i) (K * d i)
      rw [show K * x i + K * d i = K * (x i + d i) by ring] at hx
      rw [show K * y i + K * d i = K * (y i + d i) by ring] at hy
      have hp1 : p i ≤ 1 := card_resid_le_one hMz (by omega) j
      have hq1 : q i ≤ 1 := card_resid_le_one hMz (by omega) j'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp1 with h | h <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with h' | h' <;>
        simp [h, h']
    · push Not at hdk
      have hKd : (M : ℝ) ≤ K * d i := by
        rw [hK]; push_cast
        nlinarith
      have hc : (M : ℤ) ≤ ⌊K * d i⌋ := Int.le_floor.mpr (by exact_mod_cast hKd)
      have hx := floor_le_ceil_add_sub (K * x i) (K * d i)
      have hy := floor_le_ceil_add_sub (K * y i) (K * d i)
      rw [show K * x i + K * d i = K * (x i + d i) by ring] at hx
      rw [show K * y i + K * d i = K * (y i + d i) by ring] at hy
      have hp1 : 1 ≤ p i := one_le_card_resid hMz (by omega) hj.1 hj.2
      have hq1 : 1 ≤ q i := one_le_card_resid hMz (by omega) hj'.1 hj'.2
      zify
      have hp1' : (1 : ℤ) ≤ p i := by exact_mod_cast hp1
      have hq1' : (1 : ℤ) ≤ q i := by exact_mod_cast hq1
      nlinarith [mul_nonneg (sub_nonneg.mpr hp1') (sub_nonneg.mpr hq1')]
  -- lattice points of distinct boxes are distinct, and there are only `k²` of them
  have hlat : ∑ i, p i * q i ≤ k * k := by
    classical
    set T : Fin n → Finset (ℤ × ℤ) := fun i =>
      resid (Ico ⌈K * x i⌉ ⌈K * (x i + d i)⌉) M j ×ˢ
        resid (Ico ⌈K * y i⌉ ⌈K * (y i + d i)⌉) M j' with hT
    have hTcard : ∀ i, (T i).card = p i * q i := fun i => card_product _ _
    have hmem : ∀ i (t t' : ℤ), (t, t') ∈ T i →
        x i ≤ t / K ∧ t / K < x i + d i ∧ y i ≤ t' / K ∧ t' / K < y i + d i := by
      intro i t t' h
      simp only [hT, mem_product, resid, mem_filter, mem_Ico] at h
      obtain ⟨⟨⟨a1, a2⟩, _⟩, ⟨⟨b1, b2⟩, _⟩⟩ := h
      have a1' := Int.ceil_le.mp a1
      have a2' := Int.lt_ceil.mp a2
      have b1' := Int.ceil_le.mp b1
      have b2' := Int.lt_ceil.mp b2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [le_div_iff₀ hKpos]; linarith
      · rw [div_lt_iff₀ hKpos]; linarith
      · rw [le_div_iff₀ hKpos]; linarith
      · rw [div_lt_iff₀ hKpos]; linarith
    have hdisjT : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
      intro i _ i' _ hne
      rw [Function.onFun, disjoint_left]
      rintro ⟨t, t'⟩ h1 h2
      obtain ⟨u1, u2, u3, u4⟩ := hmem i t t' h1
      obtain ⟨v1, v2, v3, v4⟩ := hmem i' t t' h2
      exact hdisj i i' hne _ _ u1 u2 u3 u4 v1 v2 v3 v4
    have hsub : (univ : Finset (Fin n)).biUnion T ⊆
        resid (Ico 0 ((M : ℤ) * k)) M j ×ˢ resid (Ico 0 ((M : ℤ) * k)) M j' := by
      intro z hz
      rw [mem_biUnion] at hz
      obtain ⟨i, _, hz⟩ := hz
      obtain ⟨t, t'⟩ := z
      simp only [hT, mem_product, resid, mem_filter, mem_Ico] at hz ⊢
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨b1, b2⟩, b3⟩⟩ := hz
      have hKc : ⌈K⌉ = (M : ℤ) * k := by
        rw [hK, Int.ceil_natCast]; push_cast; ring
      have cx0 : 0 ≤ ⌈K * x i⌉ := Int.ceil_nonneg (mul_nonneg hKpos.le (hx0 i))
      have cy0 : 0 ≤ ⌈K * y i⌉ := Int.ceil_nonneg (mul_nonneg hKpos.le (hy0 i))
      have cx1 : ⌈K * (x i + d i)⌉ ≤ (M : ℤ) * k := by
        rw [← hKc]; apply Int.ceil_le_ceil
        nlinarith [hx1 i]
      have cy1 : ⌈K * (y i + d i)⌉ ≤ (M : ℤ) * k := by
        rw [← hKc]; apply Int.ceil_le_ceil
        nlinarith [hy1 i]
      exact ⟨⟨⟨by omega, by omega⟩, a3⟩, ⟨⟨by omega, by omega⟩, b3⟩⟩
    calc ∑ i, p i * q i = ∑ i, (T i).card := by simp only [hTcard]
      _ = ((univ : Finset (Fin n)).biUnion T).card := (card_biUnion hdisjT).symm
      _ ≤ (resid (Ico 0 ((M : ℤ) * k)) M j ×ˢ resid (Ico 0 ((M : ℤ) * k)) M j').card :=
          card_le_card hsub
      _ = (resid (Ico 0 ((M : ℤ) * k)) M j).card *
            (resid (Ico 0 ((M : ℤ) * k)) M j').card := card_product _ _
      _ ≤ k * k := Nat.mul_le_mul (card_resid_Ico_zero_le hMz k j)
            (card_resid_Ico_zero_le hMz k j')
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hpq i
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hpj' : k * k < ∑ i, p i := hpj
  have hqj' : k * k < ∑ i, q i := hqj
  have hn' : n ≤ k * k + 1 := by rw [← sq]; exact hn
  omega

end Erdos106
