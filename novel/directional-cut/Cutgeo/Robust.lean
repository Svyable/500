/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Cutgeo.Directional

/-!
# Robustness: measurement error and edge failures

* `width_lipschitz`: moving every projected position by at most `δ` changes a width by
  at most `2δ`; `width_lipschitz_sharp` attains `2δ` with two points. So the directional
  lower bound `∑ bᵢ Wₚ(Sᵢ)` moves by at most `2δ ∑ |bᵢ|`.
* `robust_directional`: if the allocation survives the failure set `F`, the directional
  bound holds with the failed edges removed.
* Cycle `C_n` (`n ≥ 3`), unit costs, one common unit demand, one edge failure.
  - Hidden failure (capacity committed first): the optimum is exactly `n`
    (`committed_lower`, `committed_upper`).
  - Known failure (capacity chosen after the failure is revealed): the optimum is
    exactly `n - 1` (`adaptive_lower`, `adaptive_upper`; stated for the failed arc
    `n-1 → 0`, the others follow by rotation).
  - Adaptivity gap `n / (n - 1)`.
-/

open Finset

namespace Cutgeo.Robust

/-- **Width stability.** -/
theorem width_lipschitz {V : Type*} (p q : V → ℝ) (S : Finset V) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ v ∈ S, |p v - q v| ≤ δ) : |width p S - width q S| ≤ 2 * δ := by
  unfold width
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]
    have hsup : |S.sup' hS p - S.sup' hS q| ≤ δ := by
      rw [abs_le]
      constructor
      · obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_sup' hS q
        have := (abs_le.1 (h v hv)).1
        linarith [S.le_sup' p hv]
      · obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_sup' hS p
        have := (abs_le.1 (h v hv)).2
        linarith [S.le_sup' q hv]
    have hinf : |S.inf' hS p - S.inf' hS q| ≤ δ := by
      rw [abs_le]
      constructor
      · obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_inf' hS p
        have := (abs_le.1 (h v hv)).1
        linarith [S.inf'_le q hv]
      · obtain ⟨v, hv, hveq⟩ := S.exists_mem_eq_inf' hS q
        have := (abs_le.1 (h v hv)).2
        linarith [S.inf'_le p hv]
    calc |S.sup' hS p - S.inf' hS p - (S.sup' hS q - S.inf' hS q)|
        = |(S.sup' hS p - S.sup' hS q) - (S.inf' hS p - S.inf' hS q)| := by ring_nf
      _ ≤ |S.sup' hS p - S.sup' hS q| + |S.inf' hS p - S.inf' hS q| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  · simp only [hS, ↓reduceDIte, sub_self, abs_zero]
    linarith

/-- **Sharpness.** Two points `0, 1` pulled inward by `δ` lose exactly `2δ` of width. -/
theorem width_lipschitz_sharp (δ : ℝ) (h1 : 2 * δ ≤ 1) :
    width (fun v : Fin 2 => (v : ℝ)) univ -
      width (fun v : Fin 2 => (v : ℝ) + (1 - 2 * (v : ℝ)) * δ) univ = 2 * δ := by
  have hu : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu, width_pair, width_pair]
  simp only [Fin.isValue, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one]
  rw [abs_of_nonpos (by norm_num), abs_of_nonpos (by nlinarith)]
  ring

open scoped Classical in
/-- **Known failures.** If the allocation with the failed edges `F` removed is still
cut-feasible, the directional bound holds without them. -/
theorem robust_directional {V E I : Type*} [Finite V] [Fintype E] [Fintype I] (p : V → ℝ)
    (T : E → Finset V) (c : E → ℝ) (S : I → Finset V) (b : I → ℝ) (F : Finset E)
    (hfeas : ∀ A : Set V, demand S b A ≤ demand T (fun e => if e ∈ F then 0 else c e) A) :
    ∑ i, b i * width p (S i) ≤ ∑ e ∈ univ.filter (· ∉ F), c e * width p (T e) := by
  have := Fintype.ofFinite V
  have h := directional_cut p T (fun e => if e ∈ F then 0 else c e) S b (fun t _ => hfeas _)
  rw [sum_filter]
  refine h.trans (le_of_eq (sum_congr rfl (fun e _ => ?_)))
  split_ifs <;> simp

/-! ### The cycle: committed versus adaptive capacity -/

open scoped Classical in
/-- Capacity of the arcs `i → i + 1` of `ℤ/(m+2)` that cross `A`. -/
noncomputable def cross {m : ℕ} (a : Fin (m + 2) → ℝ) (A : Set (Fin (m + 2))) : ℝ :=
  ∑ i, if (i ∈ A ↔ i + 1 ∈ A) then 0 else a i

/-- Cut feasibility for one common unit demand. -/
def Feas {m : ℕ} (a : Fin (m + 2) → ℝ) : Prop :=
  ∀ A : Set (Fin (m + 2)), (∃ v, v ∈ A) → (∃ w, w ∉ A) → 1 ≤ cross a A

open scoped Classical in
/-- Arc `f` has failed. -/
noncomputable def kill {m : ℕ} (a : Fin (m + 2) → ℝ) (f : Fin (m + 2)) : Fin (m + 2) → ℝ :=
  fun i => if i = f then 0 else a i

open scoped Fin.NatCast in
/-- Every nonempty proper subset is left by an arc and entered by a different arc. -/
lemma two_arcs {m : ℕ} {A : Set (Fin (m + 2))} {v w : Fin (m + 2)} (hv : v ∈ A) (hw : w ∉ A) :
    ∃ i j, i ≠ j ∧ i ∈ A ∧ i + 1 ∉ A ∧ j ∉ A ∧ j + 1 ∈ A := by
  have exit : ∀ (B : Set (Fin (m + 2))) (x y : Fin (m + 2)), x ∈ B → y ∉ B →
      ∃ i, i ∈ B ∧ i + 1 ∉ B := by
    intro B x y hx hy
    by_contra hcon'
    have hcon : ∀ i, i ∈ B → i + 1 ∈ B := fun i hi => by
      by_contra h
      exact hcon' ⟨i, hi, h⟩
    have hall : ∀ k : ℕ, x + (Nat.cast k : Fin (m + 2)) ∈ B := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        have := hcon _ ih
        rwa [Nat.cast_succ, ← add_assoc]
    apply hy
    have := hall ((y - x : Fin (m + 2)) : ℕ)
    rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
  obtain ⟨i, hi, hi1⟩ := exit A v w hv hw
  obtain ⟨j, hj, hj1⟩ := exit Aᶜ w v hw (fun h => h hv)
  simp only [Set.mem_compl_iff, not_not] at hj hj1
  exact ⟨i, j, fun h => hj (h ▸ hi), hi, hi1, hj, hj1⟩

open scoped Classical in
/-- Hidden failure, upper bound: unit capacity on every arc survives any one failure. -/
theorem committed_upper {m : ℕ} (f : Fin (m + 2)) : Feas (kill (fun _ => (1 : ℝ)) f) := by
  intro A ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨i, j, hij, hi, hi1, hj, hj1⟩ := two_arcs hv hw
  have hnn : ∀ k ∈ (univ : Finset (Fin (m + 2))), 0 ≤ (if (k ∈ A ↔ k + 1 ∈ A) then (0 : ℝ)
      else kill (fun _ => (1 : ℝ)) f k) := by
    intro k _
    unfold kill
    split_ifs <;> norm_num
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ {i, j}) (fun k hk _ => hnn k hk)
  rw [sum_pair hij] at hsub
  unfold cross
  refine le_trans ?_ hsub
  have hiA : ¬ (i ∈ A ↔ i + 1 ∈ A) := fun h => hi1 (h.1 hi)
  have hjA : ¬ (j ∈ A ↔ j + 1 ∈ A) := fun h => hj (h.2 hj1)
  simp only [hiA, hjA, ↓reduceIte, kill]
  by_cases h1 : i = f
  · have : j ≠ f := fun h => hij (h1.trans h.symm)
    simp [h1, this]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

theorem committed_upper_cost (m : ℕ) : ∑ _i : Fin (m + 2), (1 : ℝ) = ((m + 2 : ℕ) : ℝ) := by
  simp

lemma fin_ne_of_sub {m : ℕ} {a b : Fin (m + 3)} (k : ℕ) (hk0 : 0 < k)
    (h : (a - b).val = k) : a ≠ b := by
  rintro rfl
  rw [sub_self, Fin.val_zero] at h
  omega

open scoped Classical in
/-- Hidden failure, lower bound: a committed allocation surviving every single failure
carries at least `1` on every arc, so it costs at least `n`. -/
theorem committed_lower (m : ℕ) (a : Fin (m + 3) → ℝ) (h : ∀ f, Feas (kill a f)) (i : Fin (m + 3)) :
    1 ≤ a i := by
  have hne : i + 1 ≠ i := fin_ne_of_sub 1 (by omega) (by simp)
  have hne3 : i + 1 + 1 ≠ i := fin_ne_of_sub 2 (by omega)
    (by rw [add_assoc, add_sub_cancel_left, Fin.val_add, Fin.val_one]; simp)
  have hfe := h (i + 1) {i + 1} ⟨i + 1, rfl⟩ ⟨i, fun h' => hne (Set.mem_singleton_iff.1 h').symm⟩
  unfold cross kill at hfe
  rw [sum_eq_single i] at hfe
  · have hiA : ¬ (i ∈ ({i + 1} : Set (Fin (m + 3))) ↔ i + 1 ∈ ({i + 1} : Set (Fin (m + 3)))) := by
      simp [hne.symm]
    simpa [hiA, hne.symm] using hfe
  · intro k _ hk
    by_cases hk1 : k = i + 1
    · simp [hk1]
    · have : k + 1 ≠ i + 1 := fun h' => hk (add_right_cancel h')
      have hk1' : k ≠ i + 1 := hk1
      simp [Set.mem_singleton_iff, hk1', this]
  · simp

lemma val_succ_of_ne_last {m : ℕ} (i : Fin (m + 2)) (hi : i ≠ Fin.last (m + 1)) :
    ((i + 1 : Fin (m + 2)) : ℕ) = i + 1 := by
  rw [Fin.val_add_one]
  split_ifs with h
  · exact absurd h hi
  · rfl

open scoped Classical in
/-- Known failure of arc `last → 0`, upper bound: unit capacity on the surviving path. -/
theorem adaptive_upper (m : ℕ) : Feas (kill (fun _ => (1 : ℝ)) (Fin.last (m + 1))) := by
  intro A ⟨v, hv⟩ ⟨w, hw⟩
  -- some path arc `i → i + 1` with `i ≠ last` changes membership
  have hchg : ∃ i : Fin (m + 2), i ≠ Fin.last (m + 1) ∧ ¬ (i ∈ A ↔ i + 1 ∈ A) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k : ℕ, (hk : k < m + 2) →
        ((⟨k, hk⟩ : Fin (m + 2)) ∈ A ↔ (0 : Fin (m + 2)) ∈ A) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hne : (⟨k, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have h1 := hcon ⟨k, by omega⟩ hne
        have h2 : (⟨k, by omega⟩ : Fin (m + 2)) + 1 = ⟨k + 1, hk⟩ := by
          ext; rw [val_succ_of_ne_last _ hne]
        rw [h2] at h1
        exact h1.symm.trans (ih (by omega))
    exact hw ((hall w w.isLt).2 ((hall v v.isLt).1 hv))
  obtain ⟨i, hil, hi⟩ := hchg
  unfold cross kill
  calc (1 : ℝ) = if (i ∈ A ↔ i + 1 ∈ A) then 0 else (if i = Fin.last (m + 1) then 0 else 1) := by
        simp [hi, hil]
    _ ≤ _ := single_le_sum (f := fun k => if (k ∈ A ↔ k + 1 ∈ A) then (0 : ℝ) else
        (if k = Fin.last (m + 1) then 0 else 1))
        (fun k _ => by split_ifs <;> norm_num) (mem_univ i)

theorem adaptive_upper_cost (m : ℕ) :
    ∑ i, kill (fun _ => (1 : ℝ)) (Fin.last (m + 1)) i = ((m + 2 : ℕ) : ℝ) - 1 := by
  classical
  unfold kill
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, add_zero]
  push_cast
  ring

open scoped Classical in
/-- Known failure of arc `last → 0`, lower bound: each surviving arc is the only live arc
crossing a prefix cut, so it carries at least `1`. -/
theorem adaptive_lower (m : ℕ) (a : Fin (m + 2) → ℝ)
    (h : Feas (kill a (Fin.last (m + 1)))) (j : Fin (m + 2)) (hj : j ≠ Fin.last (m + 1)) :
    1 ≤ a j := by
  have hjl : (j : ℕ) < m + 1 := by
    have := j.isLt
    have : (j : ℕ) ≠ m + 1 := fun h' => hj (Fin.ext h')
    omega
  let A : Set (Fin (m + 2)) := {v | (v : ℕ) ≤ j}
  have hfe := h A ⟨0, by simp [A]⟩ ⟨Fin.last (m + 1), by simp [A]; omega⟩
  unfold cross kill at hfe
  rw [sum_eq_single j] at hfe
  · have hjA : ¬ (j ∈ A ↔ j + 1 ∈ A) := by
      simp only [A, Set.mem_ofPred_eq, val_succ_of_ne_last j hj]
      omega
    simpa [hjA, hj] using hfe
  · intro k _ hk
    by_cases hkl : k = Fin.last (m + 1)
    · simp [hkl]
    · have : (k ∈ A ↔ k + 1 ∈ A) := by
        simp only [A, Set.mem_ofPred_eq, val_succ_of_ne_last k hkl]
        have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
        omega
      simp [this]
  · simp

/-- **Adaptivity gap** on the cycle: `n / (n - 1)`. -/
theorem adaptivity_gap (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
  have : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp
  ring

end Cutgeo.Robust
