/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
-/
module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Finset
open scoped BigOperators

namespace Svyable.SquareShear

/-- Separate the quotient excess from the symmetric part at a square endpoint. -/
theorem square_mod_shear (p u : ℕ) :
    (p + u)^2 % p = u^2 % p := by
  have e : (p + u)^2 = u^2 + (p + 2*u)*p := by ring
  rw [e, Nat.add_mul_mod_self_right]

theorem square_div_shear (p u : ℕ) (hp : 0 < p) :
    (p + u)^2 / p = p + 2*u + u^2 / p := by
  have e : (p + u)^2 = u^2 + (p + 2*u)*p := by ring
  rw [e, Nat.add_mul_div_right _ _ hp, add_comm]

def shear (m j u : ℝ) : ℝ := u^2 + j*u - j*m

/-- The offset is exactly the real polynomial at the integer remainder index. -/
theorem remainder_eq_shear (p u : ℕ) :
    (((p+u)^2 % p : ℕ) : ℝ) =
      shear (((p+u : ℕ) : ℝ)) (((u^2 / p : ℕ) : ℝ)) (u : ℝ) := by
  rw [square_mod_shear]
  have h : (p : ℝ) * (((u^2 / p : ℕ)) : ℝ) +
      (((u^2 % p : ℕ)) : ℝ) = (u : ℝ)^2 := by
    exact_mod_cast Nat.div_add_mod (u^2) p
  unfold shear
  push_cast
  nlinarith

/-- In the nonnegative part of a fixed positive shear layer, moving one
unit to the right creates a gap of at least twice the geometric scale. -/
theorem shear_gap {m j u v : ℝ} (_hm : 0 ≤ m) (hj : 0 ≤ j) (hu : 0 ≤ u)
    (hd : 0 ≤ shear m j u) (huv : u+1 ≤ v) :
    2 * Real.sqrt (j*m) ≤ shear m j v - shear m j u := by
  unfold shear at hd ⊢
  have hroot : Real.sqrt (j*m) ≤ u+j/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg j]⟩
  have hprod : 0 ≤ (v-u-1)*(v+u+j) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- One first surviving point, then an exact harmonic tariff for separated
positive offsets. This does not assume independent positions. -/
theorem layer_charge (k : ℕ) (d : ℕ → ℝ) (L s : ℝ)
    (hL : 0 < L) (hs : 0 < s) (h0 : L ≤ d 0)
    (hstep : ∀ i < k, s ≤ d (i+1) - d i) :
    ∑ i ∈ range (k+1), 1/d i ≤
      1/L + ∑ i ∈ range k, 1/(s*(i+1 : ℕ)) := by
  have hrank : ∀ i ≤ k, L + (i : ℝ)*s ≤ d i := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep i (by omega)
      push_cast
      linarith
  have hterm : ∀ i ∈ range k, 1/d (i+1) ≤ 1/(s*(i+1 : ℕ)) := by
    intro i hi
    have h1 := hrank (i+1) (by simpa using Nat.succ_le_of_lt (mem_range.mp hi))
    apply one_div_le_one_div_of_le (by positivity)
    push_cast at h1 ⊢
    nlinarith
  have hsum := sum_le_sum hterm
  have hfirst := one_div_le_one_div_of_le hL h0
  rw [sum_range_succ']
  linarith

/-- The fixed-layer consumer, with the rank steps and the row's first
offset explicit. -/
theorem shear_layer_charge (k : ℕ) (u : ℕ → ℝ) (m j L : ℝ)
    (hm : 0 < m) (hj : 0 < j) (hL : 0 < L)
    (hu : ∀ i ≤ k, 0 ≤ u i)
    (hd : ∀ i ≤ k, 0 ≤ shear m j (u i))
    (hstep : ∀ i < k, u i + 1 ≤ u (i+1))
    (h0 : L ≤ shear m j (u 0)) :
    ∑ i ∈ range (k+1), 1/shear m j (u i) ≤
      1/L + ∑ i ∈ range k, 1/((2*Real.sqrt (j*m))*(i+1 : ℕ)) := by
  apply layer_charge k (fun i => shear m j (u i)) L (2*Real.sqrt (j*m))
    hL (by positivity) h0
  intro i hi
  exact shear_gap hm.le hj.le (hu i hi.le) (hd i hi.le) (hstep i hi)

/-- The small-prime wheel really excludes all non-anchor offsets through y;
the condition is explicit rather than inferred from sparsity. -/
theorem wheel_forces_offset_gt {m y a : ℕ}
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ y → p ∣ m)
    (ha : 1 < a)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ a → ¬ p ∣ m^2-a) :
    y < a := by
  by_contra h
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hpa : a.minFac ≤ a := Nat.minFac_le (by omega)
  have hpm : a.minFac ∣ m := hdiv _ hp (by omega)
  have hpn : a.minFac ∣ m^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hpm m
  exact hrough _ hp hpa (Nat.dvd_sub hpn (Nat.minFac_dvd a))

/-- Explicit quotient control: 121 - 7*17 = 2, with shear index 2. -/
theorem quotient_control :
    (7+4 : ℕ)^2 / 7 = 17 ∧ (7+4 : ℕ)^2 % 7 = 2 ∧
      shear 11 2 4 = 2 := by
  norm_num [shear]

/-- The zero-shear layer is not separated by a positive j-scale. -/
theorem zero_shear (m u : ℝ) : shear m 0 u = u^2 := by
  simp [shear]

#print axioms square_mod_shear
#print axioms square_div_shear
#print axioms remainder_eq_shear
#print axioms shear_gap
#print axioms layer_charge
#print axioms shear_layer_charge
#print axioms wheel_forces_offset_gt
#print axioms quotient_control
#print axioms zero_shear

end Svyable.SquareShear

namespace Svyable.SquareShear

/-- A reciprocal-root prefix costs at most twice the square root of its
length. No asymptotic or prime-counting input. -/
theorem invsqrt_prefix_le (k : ℕ) :
    (∑ j ∈ range k, 1/Real.sqrt ((j:ℝ)+1)) ≤ 2*Real.sqrt (k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hA : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
    have hB : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have hsqA := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
    have hsqB := Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
    have hstep : 1/Real.sqrt ((k:ℝ)+1) ≤
        2*(Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ)) := by
      apply (div_le_iff₀ hB).2
      nlinarith [sq_nonneg (Real.sqrt ((k:ℝ)+1)-Real.sqrt (k:ℝ))]
    linarith only [ih,hstep]

theorem invsq_prefix_le (k : ℕ) :
    (∑ i ∈ range (k+1), 1/((i:ℝ)+1)^2) ≤ 2-1/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h1 : 0 < (k:ℝ)+1 := by positivity
    have h2 : 0 < (k:ℝ)+1+1 := by positivity
    have hstep : 1/((k:ℝ)+1+1)^2 ≤
        1/((k:ℝ)+1)-1/((k:ℝ)+1+1) := by
      field_simp [h1.ne',h2.ne']
      nlinarith
    linarith only [ih,hstep]

/-- Reverse the layer/rank summation. Layers and positive ranks are
zero-indexed in this finite statement. For each fixed rank, any active
layer must fit its separated offset below the global height m. -/
theorem rank_layer_row_le (m : ℝ) (hm : 0 < m) (i : ℕ)
    (T : Finset ℕ) (d : ℕ → ℝ)
    (hsep : ∀ j ∈ T, 2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m) ≤ d j)
    (hupper : ∀ j ∈ T, d j ≤ m) :
    ∑ j ∈ T, 1/d j ≤ 1/(2*((i:ℝ)+1)^2) := by
  classical
  by_cases hT : T.Nonempty
  · let k := T.max' hT
    have hk : k ∈ T := Finset.max'_mem _ _
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
    have hsi : 0 < (i:ℝ)+1 := by positivity
    have hsq := Real.sq_sqrt hm.le
    have hroot : 2*((i:ℝ)+1)*Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt m := by
      have h := (hsep k hk).trans (hupper k hk)
      rw [Real.sqrt_mul (by positivity : 0 ≤ (k:ℝ)+1)] at h
      apply (le_of_mul_le_mul_right ?_ hsm)
      nlinarith only [h,hsq]
    have hsub : T ⊆ range (k+1) := fun j hj => mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_max' _ _ hj))
    calc
      _ ≤ ∑ j ∈ T, 1/(2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m)) := by
        apply sum_le_sum
        intro j hj
        exact one_div_le_one_div_of_le (by positivity) (hsep j hj)
      _ ≤ ∑ j ∈ range (k+1), 1/(2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (1/(2*((i:ℝ)+1)*Real.sqrt m)) *
          ∑ j ∈ range (k+1), 1/Real.sqrt ((j:ℝ)+1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [Real.sqrt_mul (by positivity : 0 ≤ (j:ℝ)+1)]
        have hsj : 0 < Real.sqrt ((j:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
        field_simp [hsi.ne',hsm.ne',hsj.ne']
      _ ≤ (1/(2*((i:ℝ)+1)*Real.sqrt m))* (2*Real.sqrt ((k:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_succ] using invsqrt_prefix_le (k+1)
      _ ≤ _ := by
        apply (le_div_iff₀ (show 0 < 2*((i:ℝ)+1)^2 by positivity)).2
        calc
          _ = (2*((i:ℝ)+1)*Real.sqrt ((k:ℝ)+1))/Real.sqrt m := by
            field_simp [hsm.ne',hsi.ne']
          _ ≤ 1 := (div_le_iff₀ hsm).2 (by simpa using hroot)
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simpa [he] using (show 0 ≤ 1/(2*((i:ℝ)+1)^2) by positivity)

/-- All non-first survivors in all positive layers have total weight
at most one, independently of the number of layers. -/
theorem rank_layer_collapse (m : ℝ) (hm : 0 < m) (K : ℕ)
    (T : ℕ → Finset ℕ) (d : ℕ → ℕ → ℝ)
    (hsep : ∀ i < K, ∀ j ∈ T i, 2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m) ≤ d i j)
    (hupper : ∀ i < K, ∀ j ∈ T i, d i j ≤ m) :
    ∑ i ∈ range K, ∑ j ∈ T i, 1/d i j ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ range K, 1/(2*((i:ℝ)+1)^2) := by
      apply sum_le_sum
      intro i hi
      exact rank_layer_row_le m hm i (T i) (d i)
        (hsep i (mem_range.mp hi)) (hupper i (mem_range.mp hi))
    _ = (1/2:ℝ)*∑ i ∈ range K, 1/((i:ℝ)+1)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_mul_div_comm, one_mul]
    _ ≤ 1 := by
      cases K with
      | zero => simp
      | succ k =>
        have h := invsq_prefix_le k
        have hnon : 0 ≤ (1:ℝ)/((k:ℝ)+1) := by positivity
        linarith

end Svyable.SquareShear
#print axioms Svyable.SquareShear.invsqrt_prefix_le
#print axioms Svyable.SquareShear.invsq_prefix_le
#print axioms Svyable.SquareShear.rank_layer_row_le
#print axioms Svyable.SquareShear.rank_layer_collapse


namespace Svyable.SquareShear

/-- A sparse set of layer indices can only buy the reciprocal-root tariff
of its small-index part plus one bounded charge per remaining index. -/
theorem sparse_invsqrt_le (T : Finset ℕ) (Q : ℕ) (hQ : 0 < Q) :
    (∑ j ∈ T, 1/Real.sqrt ((j:ℝ)+1)) ≤
      2*Real.sqrt (Q:ℝ) + (T.card:ℝ)/Real.sqrt (Q:ℝ) := by
  let A := T.filter (fun j => j < Q)
  let B := T.filter (fun j => ¬j < Q)
  have hA : A ⊆ range Q := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  have ha : (∑ j ∈ A, 1/Real.sqrt ((j:ℝ)+1)) ≤ 2*Real.sqrt (Q:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)).trans
      (invsqrt_prefix_le Q)
  have hp : 0 < Real.sqrt (Q:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hQ)
  have hb : (∑ j ∈ B, 1/Real.sqrt ((j:ℝ)+1)) ≤ (T.card:ℝ)/Real.sqrt (Q:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ B, 1/Real.sqrt (Q:ℝ) := by
        apply sum_le_sum
        intro j hj
        have h := Nat.le_of_not_gt (mem_filter.mp hj).2
        exact one_div_le_one_div_of_le hp (Real.sqrt_le_sqrt (by exact_mod_cast (show Q ≤ j+1 by omega)))
      _ = (B.card:ℝ)/Real.sqrt (Q:ℝ) := by
        simp [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast card_le_card (filter_subset _ _ : B ⊆ T)) hp.le
  have he : (∑ j ∈ T, 1/Real.sqrt ((j:ℝ)+1)) =
      (∑ j ∈ A, 1/Real.sqrt ((j:ℝ)+1)) + ∑ j ∈ B, 1/Real.sqrt ((j:ℝ)+1) :=
    (sum_filter_add_sum_filter_not T (fun j => j < Q)
      (fun j => 1/Real.sqrt ((j:ℝ)+1))).symm
  linarith only [he,ha,hb]

/-- Complementing height-based charging by the actual number of active layers.
In square semiprime rows, one prime factor per layer bounds this cardinality. -/
theorem rank_layer_sparse_row_le (m : ℝ) (hm : 0 < m) (i : ℕ)
    (T : Finset ℕ) (d : ℕ → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (hsep : ∀ j ∈ T, 2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m) ≤ d j) :
    ∑ j ∈ T, 1/d j ≤
      (1/(2*((i:ℝ)+1)*Real.sqrt m)) *
        (2*Real.sqrt (Q:ℝ) + (T.card:ℝ)/Real.sqrt (Q:ℝ)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hsi : 0 < (i:ℝ)+1 := by positivity
  calc
    _ ≤ ∑ j ∈ T, 1/(2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m)) := by
      apply sum_le_sum
      intro j hj
      exact one_div_le_one_div_of_le (by positivity) (hsep j hj)
    _ = (1/(2*((i:ℝ)+1)*Real.sqrt m)) *
        ∑ j ∈ T, 1/Real.sqrt ((j:ℝ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [Real.sqrt_mul (by positivity : 0 ≤ (j:ℝ)+1)]
      have hj : 0 < Real.sqrt ((j:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
      field_simp [hsm.ne',hsi.ne',hj.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_invsqrt_le T Q hQ) (by positivity)

/-- Positive ranks past a cutoff have an elementary uniform reciprocal-square tail. -/
theorem invsq_shifted_tail_le (r k : ℕ) (hr : 0 < r) :
    (∑ i ∈ range k, 1/((r:ℝ)+(i:ℝ)+1)^2) ≤
      1/(r:ℝ)-1/((r:ℝ)+(k:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h1 : 0 < (r:ℝ)+(k:ℝ) := by positivity
    have h2 : 0 < (r:ℝ)+(k:ℝ)+1 := by positivity
    have hstep : 1/((r:ℝ)+(k:ℝ)+1)^2 ≤
        1/((r:ℝ)+(k:ℝ))-1/((r:ℝ)+(k:ℝ)+1) := by
      field_simp [h1.ne',h2.ne']
      nlinarith
    simp only [←add_assoc]
    linarith only [ih,hstep]

/-- The height tariff controls all late ranks and the cardinal tariff
controls the first R ranks. For H/m tending to zero, this bound tends
to zero after choosing R large and then m large. -/
theorem rank_layer_sparse_collapse (m : ℝ) (hm : 0 < m) (K R H : ℕ)
    (hR : 0 < R) (hH : 0 < H) (T : ℕ → Finset ℕ) (d : ℕ → ℕ → ℝ)
    (hcard : ∀ i < K, (T i).card ≤ H)
    (hsep : ∀ i < K, ∀ j ∈ T i, 2*((i:ℝ)+1)*Real.sqrt (((j:ℝ)+1)*m) ≤ d i j)
    (hupper : ∀ i < K, ∀ j ∈ T i, d i j ≤ m) :
    ∑ i ∈ range K, ∑ j ∈ T i, 1/d i j ≤
      (R:ℝ)*((2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ))/(2*Real.sqrt m)) +
      1/(2*(R:ℝ)) := by
  let C := (2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ))/(2*Real.sqrt m)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrow (i : ℕ) (hi : i < K) : (∑ j ∈ T i, 1/d i j) ≤ C := by
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
    have hsh : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hH)
    calc
      _ ≤ (1/(2*((i:ℝ)+1)*Real.sqrt m))*
          (2*Real.sqrt (H:ℝ)+((T i).card:ℝ)/Real.sqrt (H:ℝ)) :=
        rank_layer_sparse_row_le m hm i (T i) (d i) H hH (hsep i hi)
      _ ≤ (1/(2*Real.sqrt m))*(2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ)) := by
        apply mul_le_mul
        · apply one_div_le_one_div_of_le (by positivity)
          nlinarith [show 0 ≤ (i:ℝ) by positivity]
        · have hcast : ((T i).card:ℝ) ≤ (H:ℝ) := by exact_mod_cast hcard i hi
          exact add_le_add_right (div_le_div_of_nonneg_right hcast hsh.le) _
        · positivity
        · positivity
      _ = C := by dsimp [C]; ring
  by_cases hKR : K ≤ R
  · calc
      _ ≤ ∑ _i ∈ range K, C := sum_le_sum (fun i hi => hrow i (mem_range.mp hi))
      _ = (K:ℝ)*C := by simp [sum_const,nsmul_eq_mul]
      _ ≤ (R:ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hKR) hC
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · let L := K-R
    have hK : K=R+L := by dsimp [L]; omega
    rw [hK,sum_range_add]
    have hf : (∑ i ∈ range R, ∑ j ∈ T i, 1/d i j) ≤ (R:ℝ)*C := by
      calc
        _ ≤ ∑ _i ∈ range R, C := sum_le_sum (fun i hi => hrow i (by have := mem_range.mp hi; omega))
        _ = _ := by simp [sum_const,nsmul_eq_mul]
    have ht : (∑ i ∈ range L, ∑ j ∈ T (R+i), 1/d (R+i) j) ≤ 1/(2*(R:ℝ)) := by
      calc
        _ ≤ ∑ i ∈ range L, 1/(2*((R:ℝ)+(i:ℝ)+1)^2) := by
          apply sum_le_sum
          intro i hi
          have hh : R+i<K := by have := mem_range.mp hi; omega
          simpa only [Nat.cast_add] using
            rank_layer_row_le m hm (R+i) (T (R+i)) (d (R+i)) (hsep _ hh) (hupper _ hh)
        _ = (1/2:ℝ)*∑ i ∈ range L, 1/((R:ℝ)+(i:ℝ)+1)^2 := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [div_mul_div_comm,one_mul]
        _ ≤ _ := by
          have h := invsq_shifted_tail_le R L hR
          have hpos : 0 ≤ 1/((R:ℝ)+(L:ℝ)) := by positivity
          have he : 1/(2*(R:ℝ)) = (1/2)*(1/(R:ℝ)) := by
            rw [div_mul_div_comm,one_mul]
          rw [he]
          linarith only [h,hpos]
    exact add_le_add hf ht

end Svyable.SquareShear
#print axioms Svyable.SquareShear.sparse_invsqrt_le
#print axioms Svyable.SquareShear.rank_layer_sparse_row_le
#print axioms Svyable.SquareShear.invsq_shifted_tail_le
#print axioms Svyable.SquareShear.rank_layer_sparse_collapse


namespace Svyable.SquareShear

def actualLayer (m u : ℕ) : ℕ := u^2/(m-u)

def actualOffset (m u : ℕ) : ℕ := m^2%(m-u)

/-- The rank counts only genuine earlier retained points of the same layer. -/
def actualRank (m : ℕ) (U : Finset ℕ) (u : ℕ) : ℕ :=
  (U.filter (fun v => actualLayer m v = actualLayer m u ∧ v < u)).card

theorem actualOffset_eq_shear {m u : ℕ} (hu : u < m) :
    (actualOffset m u : ℝ) = shear m (actualLayer m u) u := by
  have he : m-u+u=m := by omega
  have h := remainder_eq_shear (m-u) u
  rw [he] at h
  exact h

/-- The shear gap grows linearly in the actual distance, not only for
consecutive retained points. -/
theorem shear_distance_gap {m j u v : ℝ} (hj : 0 ≤ j) (hu : 0 ≤ u)
    (hd : 0 ≤ shear m j u) (huv : u ≤ v) :
    2*(v-u)*Real.sqrt (j*m) ≤ shear m j v - shear m j u := by
  unfold shear at hd ⊢
  have hroot : Real.sqrt (j*m) ≤ u+j/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg j]⟩
  have hp := mul_nonneg (sub_nonneg.mpr huv)
    (show 0 ≤ v+u+j-2*Real.sqrt (j*m) by linarith)
  nlinarith only [hp]

/-- Rank is a genuine geometric charge: its cardinality is bounded by
the distance to the first earlier retained point of that layer. -/
theorem actual_rank_gap (m : ℕ) (U : Finset ℕ) (u : ℕ)
    (hu : u < m) (hU : ∀ v ∈ U, v < m) :
    2*(actualRank m U u : ℝ)*Real.sqrt ((actualLayer m u:ℝ)*m) ≤ actualOffset m u := by
  classical
  let E := U.filter (fun v => actualLayer m v = actualLayer m u ∧ v < u)
  by_cases hE : E.Nonempty
  · let v := E.min' hE
    have hv : v ∈ E := Finset.min'_mem _ _
    have hvU := (Finset.mem_filter.mp hv).1
    have hvl := (Finset.mem_filter.mp hv).2.1
    have hvu := (Finset.mem_filter.mp hv).2.2
    have hsub : E ⊆ Finset.Ico v u := by
      intro x hx
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hx,(Finset.mem_filter.mp hx).2.2⟩
    have hcard : actualRank m U u ≤ u-v := by
      have h := Finset.card_le_card hsub
      simpa [actualRank,E] using h
    have hvR : (v:ℝ) ≤ (u:ℝ) := by exact_mod_cast hvu.le
    have hrank : (actualRank m U u:ℝ) ≤ (u:ℝ)-(v:ℝ) := by
      have hnat : actualRank m U u + v ≤ u := by omega
      have hcast : (actualRank m U u:ℝ)+(v:ℝ) ≤ (u:ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hs := actualOffset_eq_shear (hU v hvU)
    rw [hvl] at hs
    have hnon : 0 ≤ shear (m:ℝ) (actualLayer m u) v := by rw [←hs]; positivity
    have hg := shear_distance_gap (m := (m:ℝ)) (j := (actualLayer m u:ℝ))
      (u := (v:ℝ)) (v := (u:ℝ)) (by positivity) (by positivity) hnon hvR
    have ha := actualOffset_eq_shear hu
    rw [←ha,←hs] at hg
    have hmul := mul_le_mul_of_nonneg_right hrank
      (Real.sqrt_nonneg ((actualLayer m u:ℝ)*m))
    nlinarith only [hg,hmul,show 0 ≤ (actualOffset m v:ℝ) by positivity]
  · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    have hz : actualRank m U u=0 := by
      change E.card = 0
      simp [he]
    simp [hz]

/-- The actual smaller prime determines its shear layer uniquely.
For each rank, distinct active layers inject into the prime population. -/
theorem actual_prime_layer_card (m : ℕ) (T : Finset ℕ) (u : ℕ → ℕ)
    (hu : ∀ j ∈ T, u j < m)
    (hp : ∀ j ∈ T, (m-u j).Prime)
    (hl : ∀ j ∈ T, actualLayer m (u j) = j+1) :
    T.card ≤ ((Finset.range (m+1)).filter Nat.Prime).card := by
  classical
  let f := fun j => m-u j
  have hi : Set.InjOn f T := by
    intro j hj k hk he
    have hju := hu j hj
    have hku := hu k hk
    change m-u j=m-u k at he
    have heu : u j=u k := by omega
    have h1 := hl j hj
    have h2 := hl k hk
    rw [heu,h2] at h1
    omega
  have hs : T.image f ⊆ (Finset.range (m+1)).filter Nat.Prime := by
    intro p h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega),hp j hj⟩
  have hc := Finset.card_le_card hs
  rwa [Finset.card_image_of_injOn hi] at hc

/-- Actual prime-row consumer of the sparse rank/layer tariff. Only the
indexing of the retained points remains a separate finite-sum adapter. -/
theorem actual_nonfirst_prime_tariff (m K R H : ℕ) (hm : 0 < m)
    (hR : 0 < R) (hH : 0 < H)
    (hpop : ((Finset.range (m+1)).filter Nat.Prime).card ≤ H)
    (U : Finset ℕ) (hU : ∀ v ∈ U, v < m)
    (T : ℕ → Finset ℕ) (u : ℕ → ℕ → ℕ)
    (hmem : ∀ i < K, ∀ j ∈ T i, u i j ∈ U)
    (hp : ∀ i < K, ∀ j ∈ T i, (m-u i j).Prime)
    (hl : ∀ i < K, ∀ j ∈ T i, actualLayer m (u i j) = j+1)
    (hr : ∀ i < K, ∀ j ∈ T i, actualRank m U (u i j) = i+1) :
    ∑ i ∈ range K, ∑ j ∈ T i, 1/(actualOffset m (u i j):ℝ) ≤
      (R:ℝ)*((2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ))/(2*Real.sqrt (m:ℝ))) +
      1/(2*(R:ℝ)) := by
  apply rank_layer_sparse_collapse (m:ℝ) (by exact_mod_cast hm) K R H hR hH T
    (fun i j => (actualOffset m (u i j):ℝ))
  · intro i hi
    exact (actual_prime_layer_card m (T i) (u i)
      (fun j hj => hU _ (hmem i hi j hj)) (hp i hi) (hl i hi)).trans hpop
  · intro i hi j hj
    have h := actual_rank_gap m U (u i j) (hU _ (hmem i hi j hj)) hU
    rw [hl i hi j hj,hr i hi j hj] at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  · intro i hi j hj
    have huu := hU _ (hmem i hi j hj)
    have hmod := Nat.mod_lt (m^2) (show 0 < m-u i j by omega)
    exact_mod_cast (show actualOffset m (u i j) ≤ m by unfold actualOffset; omega)

end Svyable.SquareShear
#print axioms Svyable.SquareShear.actualOffset_eq_shear
#print axioms Svyable.SquareShear.shear_distance_gap
#print axioms Svyable.SquareShear.actual_rank_gap
#print axioms Svyable.SquareShear.actual_prime_layer_card
#print axioms Svyable.SquareShear.actual_nonfirst_prime_tariff


namespace Svyable.SquareShear

/-- In a single shear layer, distinct retained positions have strictly
ordered ranks. This proves the injectivity needed for the finite ledger. -/
theorem actualRank_strict {m u v : ℕ} {U : Finset ℕ} (hu : u ∈ U)
    (huv : u < v) (hl : actualLayer m u = actualLayer m v) :
    actualRank m U u < actualRank m U v := by
  classical
  unfold actualRank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    have h := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h.1,h.2.1.trans hl,h.2.2.trans huv⟩
  · intro he
    have hv : u ∈ U.filter (fun x => actualLayer m x = actualLayer m v ∧ x < v) :=
      Finset.mem_filter.mpr ⟨hu,hl,huv⟩
    rw [←he] at hv
    exact (lt_irrefl u) (Finset.mem_filter.mp hv).2.2

def actualNonfirst (m : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun u => 0 < actualRank m U u ∧ 0 < actualLayer m u)

/-- Full unordered finite-family form of the nonfirst positive-layer bound.
All indexing is computed from the finite set, not supplied as a premise. -/
theorem actual_nonfirst_sum_le (m R H : ℕ) (hm : 0 < m)
    (hR : 0 < R) (hH : 0 < H)
    (hpop : ((Finset.range (m+1)).filter Nat.Prime).card ≤ H)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u < m)
    (hp : ∀ u ∈ U, (m-u).Prime) :
    ∑ u ∈ actualNonfirst m U, 1/(actualOffset m u:ℝ) ≤
      (R:ℝ)*((2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ))/(2*Real.sqrt (m:ℝ))) +
      1/(2*(R:ℝ)) := by
  classical
  let V := actualNonfirst m U
  let K := U.card
  let S := fun i : ℕ => V.filter (fun u => actualRank m U u = i+1)
  let key := fun u : ℕ => actualLayer m u-1
  let T := fun i : ℕ => (S i).image key
  let a := fun i j : ℕ => if h : ∃ u ∈ S i, key u=j then Classical.choose h else 0
  have hV (u : ℕ) (hu : u ∈ V) :
      u ∈ U ∧ 0 < actualRank m U u ∧ 0 < actualLayer m u :=
    Finset.mem_filter.mp hu
  have hainj (i : ℕ) : Set.InjOn key (S i) := by
    intro u hu v hv he
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have h1 := hV _ hu'.1
    have h2 := hV _ hv'.1
    have hl : actualLayer m u=actualLayer m v := by dsimp [key] at he; omega
    rcases lt_trichotomy u v with hlt|hEq|hgt
    · have h := actualRank_strict h1.1 hlt hl
      omega
    · exact hEq
    · have h := actualRank_strict h2.1 hgt hl.symm
      omega
  have ha (i j : ℕ) (hj : j ∈ T i) : a i j ∈ S i ∧ key (a i j)=j := by
    have he : ∃ u ∈ S i, key u=j := Finset.mem_image.mp hj
    dsimp [a]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  have hrows (i : ℕ) :
      (∑ j ∈ T i, 1/(actualOffset m (a i j):ℝ)) =
        ∑ u ∈ S i, 1/(actualOffset m u:ℝ) := by
    change (∑ j ∈ (S i).image key, 1/(actualOffset m (a i j):ℝ)) = _
    rw [Finset.sum_image (hainj i)]
    apply Finset.sum_congr rfl
    intro u hu
    have hj : key u ∈ T i := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have h := ha i (key u) hj
    rw [hainj i h.1 hu h.2]
  have hindex : (∑ i ∈ range K, ∑ u ∈ S i, 1/(actualOffset m u:ℝ)) =
      ∑ u ∈ V, 1/(actualOffset m u:ℝ) := by
    dsimp [S]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    have hpos := (hV u hu).2.1
    have hle : actualRank m U u ≤ K := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (actualRank m U u-1)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb
      rw [ite_eq_right (by omega)]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have hsum :
      (∑ i ∈ range K, ∑ j ∈ T i, 1/(actualOffset m (a i j):ℝ)) =
      ∑ u ∈ V, 1/(actualOffset m u:ℝ) := by
    simp_rw [hrows]
    exact hindex
  rw [←hsum]
  apply actual_nonfirst_prime_tariff m K R H hm hR hH hpop U hU T a
  · intro i _ j hj
    exact (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).1
  · intro i _ j hj
    exact hp _ (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).1
  · intro i _ j hj
    have h := (ha i j hj).2
    have hpos := (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).2.2
    dsimp [key] at h
    omega
  · intro i _ j hj
    exact (Finset.mem_filter.mp (ha i j hj).1).2

end Svyable.SquareShear
#print axioms Svyable.SquareShear.actualRank_strict
#print axioms Svyable.SquareShear.actual_nonfirst_sum_le


namespace Svyable.SquareShear
open Filter
open scoped Topology

/-- The prime population is sparse. Use the actual Chebyshev bound at the
pinned Mathlib version, not an assumed prime-density limit. -/
theorem prime_population_ratio_tendsto_zero :
    Tendsto (fun m : ℕ => (Nat.primeCounting m:ℝ)/(m:ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ m : ℕ in atTop,
      (Nat.primeCounting m:ℝ) ≤ (Real.log 4+1)*(m:ℝ)/Real.log (m:ℝ) := by
    filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))] with m h
    simpa using h
  have hlog : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hlim : Tendsto (fun m : ℕ => (Real.log 4+1)/Real.log (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [hb,eventually_ge_atTop (2:ℕ)] with m h hm
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < m by omega) : 0 < (m:ℝ))).2
  exact h.trans_eq (by ring)

/-- For every family of retained smaller-prime positions at square
endpoints, all nonfirst positive-layer mass vanishes. No claim about
the first survivors or other factor depths follows. -/
theorem actual_nonfirst_sum_tendsto_zero (U : ℕ → Finset ℕ)
    (hU : ∀ m u, u ∈ U m → u < m)
    (hp : ∀ m u, u ∈ U m → (m-u).Prime) :
    Tendsto (fun m : ℕ => ∑ u ∈ actualNonfirst m (U m),1/(actualOffset m u:ℝ))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt ((Nat.primeCounting m:ℝ)/(m:ℝ))) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt (x := (0:ℝ)).tendsto.comp
      prime_population_ratio_tendsto_zero
    rw [Real.sqrt_zero] at ht
    exact ht
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun m => ha.trans_le (Finset.sum_nonneg fun _ _ => by positivity)
  · intro ε hε
    obtain ⟨R,hR⟩ := exists_nat_gt (1/ε)
    have hRp : 0<R := by
      have hp' : 0 < (R:ℝ) := (by positivity : (0:ℝ)<1/ε).trans hR
      exact_mod_cast hp'
    have ht : 1/(2*(R:ℝ)) < ε/2 := by
      have hrp : 0 < (R:ℝ) := by exact_mod_cast hRp
      have h := (div_lt_iff₀ hε).1 hR
      apply (div_lt_iff₀ (show 0 < 2*(R:ℝ) by positivity)).2
      nlinarith only [h]
    filter_upwards [(tendsto_order.1 hsqrt).2 (ε/(3*(R:ℝ))) (by positivity),
      eventually_ge_atTop (2:ℕ)] with m hm h2
    let H := ((Finset.range (m+1)).filter Nat.Prime).card
    have hH : 0<H := by
      apply Finset.card_pos.mpr
      exact ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩
    have hHe : H=Nat.primeCounting m := by
      change ((Finset.range (m+1)).filter Nat.Prime).card=_
      rw [←Nat.primesLE_eq_filter_range,Nat.primesLE_card_eq_primeCounting]
    have h := actual_nonfirst_sum_le m R H (by omega) hRp hH (by rfl)
      (U m) (hU m) (hp m)
    have hHs : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hH)
    have hratio : (H:ℝ)/Real.sqrt (H:ℝ) = Real.sqrt (H:ℝ) := by
      apply (div_eq_iff hHs.ne').2
      nlinarith [Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)]
    rw [hratio] at h
    have he : (R:ℝ)*((2*Real.sqrt (H:ℝ)+Real.sqrt (H:ℝ))/(2*Real.sqrt (m:ℝ))) =
        (3*(R:ℝ)/2)*Real.sqrt ((H:ℝ)/(m:ℝ)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ (H:ℝ))]
      ring
    rw [he,hHe] at h
    have hsmall := (lt_div_iff₀ (show 0 < 3*(R:ℝ) by positivity)).1 hm
    linarith only [h,hsmall,ht]

end Svyable.SquareShear
#print axioms Svyable.SquareShear.prime_population_ratio_tendsto_zero
#print axioms Svyable.SquareShear.actual_nonfirst_sum_tendsto_zero


namespace Svyable.SquareShear
open Filter
open scoped Topology

/-- Keep the geometric rank pool distinct from the points whose prime
rows actually enter the reciprocal sum. -/
def actualNonfirstInPool (m : ℕ) (U W : Finset ℕ) : Finset ℕ :=
  U.filter (fun u => 0 < actualRank m W u ∧ 0 < actualLayer m u)

/-- The same sparse tariff holds with arbitrary extra integer points
in the rank pool. Only the charged points must be prime positions. -/
theorem actual_nonfirst_pool_sum_le (m R H : ℕ) (hm : 0 < m)
    (hR : 0 < R) (hH : 0 < H)
    (hpop : ((Finset.range (m+1)).filter Nat.Prime).card ≤ H)
    (U W : Finset ℕ) (hUW : U ⊆ W) (hW : ∀ u ∈ W, u < m)
    (hp : ∀ u ∈ U, (m-u).Prime) :
    ∑ u ∈ actualNonfirstInPool m U W, 1/(actualOffset m u:ℝ) ≤
      (R:ℝ)*((2*Real.sqrt (H:ℝ)+(H:ℝ)/Real.sqrt (H:ℝ))/(2*Real.sqrt (m:ℝ))) +
      1/(2*(R:ℝ)) := by
  classical
  let V := actualNonfirstInPool m U W
  let K := W.card
  let S := fun i : ℕ => V.filter (fun u => actualRank m W u = i+1)
  let key := fun u : ℕ => actualLayer m u-1
  let T := fun i : ℕ => (S i).image key
  let a := fun i j : ℕ => if h : ∃ u ∈ S i, key u=j then Classical.choose h else 0
  have hV (u : ℕ) (hu : u ∈ V) :
      u ∈ U ∧ 0 < actualRank m W u ∧ 0 < actualLayer m u :=
    Finset.mem_filter.mp hu
  have hainj (i : ℕ) : Set.InjOn key (S i) := by
    intro u hu v hv he
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have h1 := hV _ hu'.1
    have h2 := hV _ hv'.1
    have hl : actualLayer m u=actualLayer m v := by dsimp [key] at he; omega
    rcases lt_trichotomy u v with hlt|hEq|hgt
    · have h := actualRank_strict (hUW h1.1) hlt hl
      omega
    · exact hEq
    · have h := actualRank_strict (hUW h2.1) hgt hl.symm
      omega
  have ha (i j : ℕ) (hj : j ∈ T i) : a i j ∈ S i ∧ key (a i j)=j := by
    have he : ∃ u ∈ S i, key u=j := Finset.mem_image.mp hj
    dsimp [a]
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  have hrows (i : ℕ) :
      (∑ j ∈ T i, 1/(actualOffset m (a i j):ℝ)) =
        ∑ u ∈ S i, 1/(actualOffset m u:ℝ) := by
    change (∑ j ∈ (S i).image key, 1/(actualOffset m (a i j):ℝ)) = _
    rw [Finset.sum_image (hainj i)]
    apply Finset.sum_congr rfl
    intro u hu
    have hj : key u ∈ T i := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have h := ha i (key u) hj
    rw [hainj i h.1 hu h.2]
  have hindex : (∑ i ∈ range K, ∑ u ∈ S i, 1/(actualOffset m u:ℝ)) =
      ∑ u ∈ V, 1/(actualOffset m u:ℝ) := by
    dsimp [S]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    have hpos := (hV u hu).2.1
    have hle : actualRank m W u ≤ K := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (actualRank m W u-1)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb
      rw [ite_eq_right (by omega)]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have hsum :
      (∑ i ∈ range K, ∑ j ∈ T i, 1/(actualOffset m (a i j):ℝ)) =
      ∑ u ∈ V, 1/(actualOffset m u:ℝ) := by
    simp_rw [hrows]
    exact hindex
  rw [←hsum]
  apply actual_nonfirst_prime_tariff m K R H hm hR hH hpop W hW T a
  · intro i _ j hj
    exact hUW (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).1
  · intro i _ j hj
    exact hp _ (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).1
  · intro i _ j hj
    have h := (ha i j hj).2
    have hpos := (hV _ (Finset.mem_filter.mp (ha i j hj).1).1).2.2
    dsimp [key] at h
    omega
  · intro i _ j hj
    exact (Finset.mem_filter.mp (ha i j hj).1).2


theorem actual_nonfirst_pool_sum_tendsto_zero (U W : ℕ → Finset ℕ)
    (hUW : ∀ m, U m ⊆ W m) (hW : ∀ m u, u ∈ W m → u < m)
    (hp : ∀ m u, u ∈ U m → (m-u).Prime) :
    Tendsto (fun m : ℕ => ∑ u ∈ actualNonfirstInPool m (U m) (W m),1/(actualOffset m u:ℝ))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt ((Nat.primeCounting m:ℝ)/(m:ℝ))) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt (x := (0:ℝ)).tendsto.comp
      prime_population_ratio_tendsto_zero
    rw [Real.sqrt_zero] at ht
    exact ht
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun m => ha.trans_le (Finset.sum_nonneg fun _ _ => by positivity)
  · intro ε hε
    obtain ⟨R,hR⟩ := exists_nat_gt (1/ε)
    have hRp : 0<R := by
      have hp' : 0 < (R:ℝ) := (by positivity : (0:ℝ)<1/ε).trans hR
      exact_mod_cast hp'
    have ht : 1/(2*(R:ℝ)) < ε/2 := by
      have hrp : 0 < (R:ℝ) := by exact_mod_cast hRp
      have h := (div_lt_iff₀ hε).1 hR
      apply (div_lt_iff₀ (show 0 < 2*(R:ℝ) by positivity)).2
      nlinarith only [h]
    filter_upwards [(tendsto_order.1 hsqrt).2 (ε/(3*(R:ℝ))) (by positivity),
      eventually_ge_atTop (2:ℕ)] with m hm h2
    let H := ((Finset.range (m+1)).filter Nat.Prime).card
    have hH : 0<H := by
      apply Finset.card_pos.mpr
      exact ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_two⟩⟩
    have hHe : H=Nat.primeCounting m := by
      change ((Finset.range (m+1)).filter Nat.Prime).card=_
      rw [←Nat.primesLE_eq_filter_range,Nat.primesLE_card_eq_primeCounting]
    have h := actual_nonfirst_pool_sum_le m R H (by omega) hRp hH (by rfl)
      (U m) (W m) (hUW m) (hW m) (hp m)
    have hHs : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hH)
    have hratio : (H:ℝ)/Real.sqrt (H:ℝ) = Real.sqrt (H:ℝ) := by
      apply (div_eq_iff hHs.ne').2
      nlinarith [Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)]
    rw [hratio] at h
    have he : (R:ℝ)*((2*Real.sqrt (H:ℝ)+Real.sqrt (H:ℝ))/(2*Real.sqrt (m:ℝ))) =
        (3*(R:ℝ)/2)*Real.sqrt ((H:ℝ)/(m:ℝ)) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ (H:ℝ))]
      ring
    rw [he,hHe] at h
    have hsmall := (lt_div_iff₀ (show 0 < 3*(R:ℝ) by positivity)).1 hm
    linarith only [h,hsmall,ht]


/-- Take the whole integer interval as the rank pool. -/
theorem integer_nonfirst_sum_tendsto_zero (U : ℕ → Finset ℕ)
    (hU : ∀ m u, u ∈ U m → u < m)
    (hp : ∀ m u, u ∈ U m → (m-u).Prime) :
    Tendsto (fun m : ℕ => ∑ u ∈ actualNonfirstInPool m (U m) (range m),
      1/(actualOffset m u:ℝ)) atTop (𝓝 0) := by
  apply actual_nonfirst_pool_sum_tendsto_zero U range
  · intro m u hu
    exact mem_range.mpr (hU m u hu)
  · intro m u hu
    exact mem_range.mp hu
  · exact hp

/-- Integer quotient layers increase as the position moves right. -/
theorem actualLayer_mono {m u v : ℕ} (huv : u ≤ v) (hv : v < m) :
    actualLayer m u ≤ actualLayer m v := by
  unfold actualLayer
  apply (Nat.le_div_iff_mul_le (by omega : 0 < m-v)).2
  calc
    u^2/(m-u)*(m-v) ≤ u^2/(m-u)*(m-u) :=
      Nat.mul_le_mul_left _ (by omega)
    _ ≤ u^2 := Nat.div_mul_le_self _ _
    _ ≤ v^2 := by gcongr

/-- A preceding integer in the layer exists exactly when the immediate
predecessor is in the layer. This includes zero-remainder predecessors. -/
theorem integerRank_pos_iff_predecessor {m u : ℕ} (hu : u < m) :
    0 < actualRank m (range m) u ↔
      0 < u ∧ actualLayer m (u-1) = actualLayer m u := by
  unfold actualRank
  rw [Finset.card_pos]
  constructor
  · rintro ⟨v,hv⟩
    have h := Finset.mem_filter.mp hv
    have hvu := h.2.2
    refine ⟨by omega,le_antisymm (actualLayer_mono (by omega) hu) ?_⟩
    rw [←h.2.1]
    exact actualLayer_mono (by omega) (by omega)
  · rintro ⟨hpos,hl⟩
    exact ⟨u-1,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hl,by omega⟩⟩

/-- The predecessor test is a sign test on the actual quadratic,
not a primality or greedy-selection test. -/
theorem predecessor_layer_iff_shear {m u : ℕ} (hu : u < m) (hpos : 0 < u) :
    actualLayer m (u-1) = actualLayer m u ↔
      0 ≤ shear (m:ℝ) (actualLayer m u:ℝ) ((u-1:ℕ):ℝ) := by
  have hv : u-1 < m := by omega
  constructor
  · intro h
    have he := actualOffset_eq_shear hv
    rw [h] at he
    rw [←he]
    positivity
  · intro hs
    apply le_antisymm (actualLayer_mono (by omega) hu)
    change actualLayer m u ≤ (u-1)^2/(m-(u-1))
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m-(u-1))).2
    have hcast : ((m-(u-1):ℕ):ℝ) = (m:ℝ)-((u-1:ℕ):ℝ) :=
      Nat.cast_sub (by omega)
    have hreal : (actualLayer m u:ℝ)*((m-(u-1):ℕ):ℝ) ≤ ((u-1:ℕ):ℝ)^2 := by
      rw [hcast]
      unfold shear at hs
      nlinarith only [hs]
    exact_mod_cast hreal

/-- The remaining first integer in a positive layer is the unique
integer crossing of the quadratic's nonnegative branch. The predecessor
must have strictly negative shear; zero has already been priced. -/
theorem first_integer_root_condition {m u : ℕ} (hu : u < m)
    (hj : 0 < actualLayer m u) :
    actualRank m (range m) u = 0 ↔
      shear (m:ℝ) (actualLayer m u:ℝ) ((u-1:ℕ):ℝ) < 0 := by
  have hpos : 0 < u := by
    by_contra h
    have he : u=0 := by omega
    simp [he,actualLayer] at hj
  have h := integerRank_pos_iff_predecessor hu
  have h' := predecessor_layer_iff_shear hu hpos
  constructor
  · intro hz
    by_contra he
    have hp := h.2 ⟨hpos,h'.2 (le_of_not_gt he)⟩
    omega
  · intro hs
    by_contra hz
    have hp := h.1 (by omega)
    exact (not_le_of_gt hs) (h'.1 hp.2)

/-- A zero remainder at the first integer still counts in the rank
pool; treating the first positive offset as free would lose this case. -/
theorem zero_root_control :
    actualLayer 20 4 = 1 ∧ actualOffset 20 4 = 0 ∧
    actualLayer 20 5 = 1 ∧ actualOffset 20 5 = 10 := by decide

end Svyable.SquareShear
#print axioms Svyable.SquareShear.actual_nonfirst_pool_sum_le
#print axioms Svyable.SquareShear.actual_nonfirst_pool_sum_tendsto_zero
#print axioms Svyable.SquareShear.integer_nonfirst_sum_tendsto_zero
#print axioms Svyable.SquareShear.actualLayer_mono
#print axioms Svyable.SquareShear.integerRank_pos_iff_predecessor
#print axioms Svyable.SquareShear.predecessor_layer_iff_shear
#print axioms Svyable.SquareShear.first_integer_root_condition
#print axioms Svyable.SquareShear.zero_root_control


namespace Svyable.SquareShear

/-- A first positive-layer integer is exactly a remainder below the
one-step shear gap. The cut uses the actual integer remainder. -/
theorem first_integer_root_iff_offset_lt {m u : ℕ} (hu : u < m)
    (hj : 0 < actualLayer m u) :
    actualRank m (range m) u = 0 ↔
      (actualOffset m u:ℝ) < 2*(u:ℝ)+(actualLayer m u:ℝ)-1 := by
  have hpos : 0 < u := by
    by_contra h
    have he : u=0 := by omega
    simp [he,actualLayer] at hj
  rw [first_integer_root_condition hu hj]
  have hc : ((u-1:ℕ):ℝ) = (u:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u)]
    norm_num
  rw [hc]
  have he := actualOffset_eq_shear hu
  unfold shear at he ⊢
  constructor <;> intro h <;> nlinarith only [he,h]

/-- The unbalanced region automatically consists of first roots.
The nonfirst reduction by itself does not price this region. -/
theorem first_root_of_unbalanced {m u : ℕ} (hu : u < m)
    (hj : 0 < actualLayer m u)
    (hb : 2*(m-u)*(m-u+1) ≤ m^2) :
    actualRank m (range m) u = 0 := by
  let p := m-u
  have hp : 0 < p := by dsimp [p]; omega
  have hm : p+u=m := by dsimp [p]; omega
  have hq : 2*(p+1) ≤ m^2/p := by
    apply (Nat.le_div_iff_mul_le hp).2
    have hh : 2*p*(p+1) ≤ m^2 := hb
    simpa only [Nat.mul_assoc, Nat.mul_comm p (p+1)] using hh
  have hq' := square_div_shear p u hp
  rw [hm] at hq'
  have hje : u^2/p = actualLayer m u := rfl
  rw [hje] at hq'
  have hlin : p+2 ≤ 2*u+actualLayer m u := by omega
  have hmod : actualOffset m u < p := Nat.mod_lt _ hp
  apply (first_integer_root_iff_offset_lt hu hj).2
  have hl : (p:ℝ)+2 ≤ 2*(u:ℝ)+(actualLayer m u:ℝ) := by exact_mod_cast hlin
  have hd : (actualOffset m u:ℝ) < (p:ℝ) := by exact_mod_cast hmod
  linarith only [hl,hd]

/-- In particular, genuinely nonfirst positive layers are in the
complement of the automatic-root region. -/
theorem nonfirst_forces_balance {m u : ℕ} (hu : u < m)
    (hj : 0 < actualLayer m u)
    (hr : 0 < actualRank m (range m) u) :
    m^2 < 2*(m-u)*(m-u+1) := by
  by_contra h
  have hz := first_root_of_unbalanced hu hj (Nat.le_of_not_gt h)
  omega

end Svyable.SquareShear
#print axioms Svyable.SquareShear.first_integer_root_iff_offset_lt
#print axioms Svyable.SquareShear.first_root_of_unbalanced
#print axioms Svyable.SquareShear.nonfirst_forces_balance


namespace Svyable.SquareShear

/-- For every prescribed positive remainder there are arbitrarily large
prime moduli on which it is a square. Euclid's factorial construction,
rather than a prime-distribution theorem, is sufficient. -/
theorem exists_large_square_residue_prime (d B : ℕ) (hd : 0 < d) :
    ∃ p x : ℕ, B < p ∧ d < p ∧ p.Prime ∧ x^2 % p = d := by
  let L := max B d
  let M := 3*(L+1).factorial
  let N := d*M^2-1
  have hM : 3 ≤ M := by
    have h := Nat.factorial_pos (L+1)
    dsimp [M]
    omega
  have hM2 : 9 ≤ M^2 := by nlinarith only [hM]
  have hmul : M^2 ≤ d*M^2 := by
    simpa using Nat.mul_le_mul_right (M^2) (show 1 ≤ d by omega)
  have hN : 1 < N := by dsimp [N]; omega
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hpN : p ∣ N := Nat.minFac_dvd _
  have hpL : L < p := by
    by_contra h
    have hpf : p ∣ (L+1).factorial := hp.dvd_factorial.mpr (by omega)
    have hpM : p ∣ M := dvd_mul_of_dvd_right hpf 3
    have hpM2 : p ∣ M^2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hpM M
    have hpD : p ∣ d*M^2 := dvd_mul_of_dvd_right hpM2 d
    have hE : d*M^2-N=1 := by dsimp [N]; omega
    have hbad : p ∣ 1 := by
      rw [←hE]
      exact Nat.dvd_sub hpD hpN
    exact hp.ne_one (Nat.dvd_one.mp hbad)
  have hpd : d < p := (le_max_right B d).trans_lt hpL
  have hpb : B < p := (le_max_left B d).trans_lt hpL
  have hE : N+1=d*M^2 := by dsimp [N]; omega
  have hx : (d*M)^2=d*N+d := by
    calc
      (d*M)^2 = d*(d*M^2) := by ring
      _ = d*(N+1) := by rw [hE]
      _ = _ := by ring
  have hmod : d*N ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpN d)
  have hmod' := hmod.add (Nat.ModEq.refl d)
  rw [zero_add] at hmod'
  refine ⟨p,d*M,hpb,hpd,hp,?_⟩
  rw [hx]
  change (d*N+d)%p=d%p at hmod'
  exact hmod'.trans (Nat.mod_eq_of_lt hpd)

/-- Distinct prescribed remainders may use distinct arbitrarily large
prime moduli. No claim is made that the quotient is prime or the
assigned factor is the least factor. -/
theorem exists_distinct_residue_primes (D : Finset ℕ) (B : ℕ)
    (hD : ∀ d ∈ D, 0 < d) :
    ∃ p x : ℕ → ℕ, Set.InjOn p D ∧
      ∀ d ∈ D, B < p d ∧ d < p d ∧ (p d).Prime ∧ (x d)^2 % p d = d := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,fun _ => 0,by simp [Set.InjOn],by simp⟩
  | @insert a D ha ih =>
    obtain ⟨p,x,hi,hp⟩ := ih (fun d hd => hD d (Finset.mem_insert_of_mem hd))
    obtain ⟨p0,x0,hp0B,hp0a,hp0,hx0⟩ :=
      exists_large_square_residue_prime a (B+∑ d ∈ D,p d)
        (hD a (Finset.mem_insert_self _ _))
    let P := fun d : ℕ => if d=a then p0 else p d
    let X := fun d : ℕ => if d=a then x0 else x d
    have hpold (d : ℕ) (hd : d ∈ D) : p d < p0 := by
      have hh : p d ≤ ∑ e ∈ D,p e :=
        Finset.single_le_sum (fun e _ => Nat.zero_le (p e)) hd
      omega
    refine ⟨P,X,?_,?_⟩
    · intro i hi' j hj' he
      have hii : i=a ∨ i∈D := Finset.mem_insert.mp hi'
      have hjj : j=a ∨ j∈D := Finset.mem_insert.mp hj'
      rcases hii with hii|hiD
      · subst i
        rcases hjj with hjj|hjD
        · subst j
          rfl
        · have hjne : j≠a := fun h => ha (h ▸ hjD)
          simp [P,hjne] at he
          exact ((hpold j hjD).ne' he).elim
      · have hine : i≠a := fun h => ha (h ▸ hiD)
        rcases hjj with hjj|hjD
        · subst j
          simp [P,hine] at he
          exact ((hpold i hiD).ne he).elim
        · have hjne : j≠a := fun h => ha (h ▸ hjD)
          simp [P,hine,hjne] at he
          exact hi hiD hjD he
    · intro d hd
      rcases Finset.mem_insert.mp hd with hda|hdD
      · subst d
        simpa [P,X] using
          (show B < p0 ∧ a < p0 ∧ p0.Prime ∧ x0^2%p0=a from
            ⟨by omega,hp0a,hp0,hx0⟩)
      · have hne : d≠a := fun h => ha (h ▸ hdD)
        simpa [P,X,hne] using hp d hdD

/-- CRT realizes the entire finite positive remainder set at arbitrarily
large square endpoints, in the automatic-first-root region. This is a
falsifier of arbitrary-prime sparsity as a first-root mass bound. -/
theorem arbitrary_first_root_remainders_with_height (D : Finset ℕ) (B H : ℕ)
    (hD : ∀ d ∈ D, 0 < d) :
    ∃ m : ℕ, ∃ p : ℕ → ℕ, H ≤ m ∧ Set.InjOn p D ∧
      ∀ d ∈ D, B < p d ∧ d < p d ∧ (p d).Prime ∧ p d < m ∧
        2*p d*(p d+1) ≤ m^2 ∧ m^2 % p d=d ∧ 2*(p d+1)≤ m := by
  classical
  obtain ⟨p,x,hi,hp⟩ := exists_distinct_residue_primes D B hD
  have hpp (d : ℕ) (hd : d ∈ D) : (p d).Prime := (hp d hd).2.2.1
  have hnon : ∀ d ∈ D,p d≠0 := fun d hd => (hpp d hd).ne_zero
  have hcop : Set.Pairwise (D : Set ℕ) (fun i j => Nat.Coprime (p i) (p j)) := by
    intro i hiD j hjD hij
    exact (Nat.coprime_primes (hpp i hiD) (hpp j hjD)).2
      (fun h => hij (hi hiD hjD h))
  let z := Nat.chineseRemainderOfFinset x p D hnon hcop
  let M := ∏ d ∈ D,p d
  have hM : 0 < M := Finset.prod_pos fun d hd => (hpp d hd).pos
  let K := H+2*(M+1)
  let m := (z:ℕ)+K*M
  have hmK : K ≤ m := calc
    K = K*1 := by simp
    _ ≤ K*M := Nat.mul_le_mul_left _ (by omega)
    _ ≤ m := by dsimp [m]; omega
  refine ⟨m,p,by dsimp [K] at hmK; omega,hi,?_⟩
  intro d hd
  have hdiv : p d ∣ M := Finset.dvd_prod_of_mem p hd
  have hmp : p d ≤ M := Nat.le_of_dvd hM hdiv
  have hbig : 2*(p d+1) ≤ m := by dsimp [K] at hmK; omega
  have hbal : 2*p d*(p d+1) ≤ m^2 := calc
    _ ≤ (2*(p d+1))^2 := by nlinarith
    _ ≤ _ := by gcongr
  have hmod : m ≡ (z:ℕ) [MOD p d] := by
    apply Nat.add_modEq_left_iff.mpr
    exact dvd_mul_of_dvd_right hdiv K
  have hmod' := (hmod.trans (z.property d hd)).pow 2
  change m^2%p d=(x d)^2%p d at hmod'
  exact ⟨(hp d hd).1,(hp d hd).2.1,hpp d hd,by omega,hbal,
    hmod'.trans (hp d hd).2.2.2,hbig⟩

/-- Preserve the original residue-only public interface. -/
theorem arbitrary_first_root_remainders (D : Finset ℕ) (B H : ℕ)
    (hD : ∀ d ∈ D, 0 < d) :
    ∃ m : ℕ, ∃ p : ℕ → ℕ, H ≤ m ∧ Set.InjOn p D ∧
      ∀ d ∈ D, B < p d ∧ d < p d ∧ (p d).Prime ∧ p d < m ∧
        2*p d*(p d+1) ≤ m^2 ∧ m^2 % p d=d := by
  obtain ⟨m,p,hm,hi,hp⟩ := arbitrary_first_root_remainders_with_height D B H hD
  refine ⟨m,p,hm,hi,?_⟩
  intro d hd
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := hp d hd
  exact ⟨h1,h2,h3,h4,h5,h6⟩

/-- Every finite positive remainder set is realized by distinct prime
columns, all positive-layer integer first roots at one square. Their
reciprocal sum is exactly the prescribed sum. The assigned primes need
not be least factors and their cofactors need not be prime. -/
theorem arbitrary_prime_first_root_pool (D : Finset ℕ) (B H : ℕ)
    (hD : ∀ d∈D,0<d) :
    ∃ m : ℕ, ∃ U : Finset ℕ, H≤ m ∧
      (∀ u∈U, u < m ∧ (m-u).Prime ∧ B < m-u ∧ 0<actualLayer m u ∧
        actualRank m (range m) u=0 ∧ 0<actualOffset m u) ∧
      U.card=D.card ∧ U.image (actualOffset m)=D ∧
      (∑ u∈U,1/(actualOffset m u:ℝ))=∑ d∈D,1/(d:ℝ) := by
  classical
  obtain ⟨m,p,hm,hi,hp⟩ := arbitrary_first_root_remainders_with_height D B H hD
  let u := fun d => m-p d
  let U := D.image u
  have huinj : Set.InjOn u D := by
    intro a ha b hb he
    apply hi ha hb
    have hpa := (hp a ha).2.2.2.1
    have hpb := (hp b hb).2.2.2.1
    change m-p a=m-p b at he
    omega
  have hrem (d : ℕ) (hd : d∈D) : actualOffset m (u d)=d := by
    have hpm := (hp d hd).2.2.2.1
    unfold actualOffset u
    rw [show m-(m-p d)=p d by omega]
    exact (hp d hd).2.2.2.2.2.1
  refine ⟨m,U,hm,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hB,_,hprime,hpm,hbal,_,hbig⟩ := hp d hd
    have hu : u d < m := by dsimp [u]; have := hprime.pos; omega
    have hpv : m-u d=p d := by dsimp [u]; omega
    have hpu : p d≤u d := by dsimp [u]; omega
    have hsq : u d≤(u d)^2 := by nlinarith
    have hj : 0<actualLayer m (u d) := by
      unfold actualLayer
      rw [hpv]
      exact Nat.div_pos (hpu.trans hsq) hprime.pos
    refine ⟨hu,by rwa [hpv],by rwa [hpv],hj,?_,?_⟩
    · apply first_root_of_unbalanced hu hj
      rwa [hpv]
    · rw [hrem d hd]
      exact hD d hd
  · exact Finset.card_image_of_injOn huinj
  · ext d
    constructor
    · intro hd
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      rw [hrem a ha] at he
      exact he ▸ ha
    · intro hd
      exact Finset.mem_image.mpr ⟨u d,Finset.mem_image.mpr ⟨d,hd,rfl⟩,hrem d hd⟩
  · change (∑ v∈D.image u,1/(actualOffset m v:ℝ))=_
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      rw [hrem d hd]
    · exact huinj

end Svyable.SquareShear
#print axioms Svyable.SquareShear.exists_large_square_residue_prime
#print axioms Svyable.SquareShear.exists_distinct_residue_primes
#print axioms Svyable.SquareShear.arbitrary_first_root_remainders

#print axioms Svyable.SquareShear.arbitrary_first_root_remainders_with_height
#print axioms Svyable.SquareShear.arbitrary_prime_first_root_pool
