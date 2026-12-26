import LemmTypeAmplification
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Topology
open Finset Filter
open TypeClassTransfer LemmEntropy LemmTypeAmplification

namespace LemmScalarAmplification

/-- Signed radix encoder, linear and collision-free on digits in [-2,5].
Unlike rectangular digit-product counting, this applies to arbitrary
restricted families of words. -/
def encode : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, v => v 0 + 8 * encode n (fun i => v i.succ)

theorem encode_add (n : ℕ) (u v : Fin n → ℤ) :
    encode n (u + v) = encode n u + encode n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change u 0 + v 0 + 8 * encode n ((fun i => u i.succ)+(fun i => v i.succ)) =
      u 0 + 8*encode n (fun i => u i.succ) + (v 0 + 8*encode n (fun i => v i.succ))
    rw [ih]
    ring

theorem encode_sub (n : ℕ) (u v : Fin n → ℤ) :
    encode n (u - v) = encode n u - encode n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change u 0 - v 0 + 8 * encode n ((fun i => u i.succ)-(fun i => v i.succ)) =
      (u 0 + 8*encode n (fun i => u i.succ)) - (v 0 + 8*encode n (fun i => v i.succ))
    rw [ih]
    ring

theorem encode_injective_on (n : ℕ) (u v : Fin n → ℤ)
    (hu : ∀ i, -2 ≤ u i ∧ u i ≤ 5) (hv : ∀ i, -2 ≤ v i ∧ v i ≤ 5)
    (h : encode n u = encode n v) : u = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    change u 0 + 8*encode n (fun i => u i.succ) =
      v 0 + 8*encode n (fun i => v i.succ) at h
    have hhead : u 0 = v 0 := by
      have hu0 := hu 0
      have hv0 := hv 0
      omega
    have htail : encode n (fun i => u i.succ) = encode n (fun i => v i.succ) := by omega
    have ht := ih (fun i => u i.succ) (fun i => v i.succ)
      (fun i => hu i.succ) (fun i => hv i.succ) htail
    funext i
    refine Fin.cases hhead (fun j => congrFun ht j) i

/-- Dropping the signed digit range creates an immediate carry collision. -/
theorem unbounded_digits_collision :
    encode 2 ![8,0] = encode 2 ![0,1] ∧ (![8,0] : Fin 2 → ℤ) ≠ ![0,1] := by
  decide +kernel

theorem project_bounds : ∀ (j : Fin 3) (i : Fin 7), -2 ≤ project j i ∧ project j i ≤ 5 := by
  decide +kernel

theorem delta_bounds : ∀ i : Fin 7, -2 ≤ delta i ∧ delta i ≤ 5 := by decide +kernel

noncomputable def pairSet {n : ℕ} (w : Fin n → Fin 7) : Finset (ℤ × ℤ) :=
  univ.image (fun v : TypeClass w =>
    (encode n (project 0 ∘ v.val), encode n (project 1 ∘ v.val)))

def pairProjection (j : Fin 3) (p : ℤ × ℤ) : ℤ := ![p.1,p.2,p.1+p.2] j

theorem pair_projection_encode {n : ℕ} (v : Fin n → Fin 7) (j : Fin 3) :
    pairProjection j (encode n (project 0 ∘ v), encode n (project 1 ∘ v)) =
      encode n (project j ∘ v) := by
  fin_cases j
  · rfl
  · rfl
  · exact (encode_add n (project 0 ∘ v) (project 1 ∘ v)).symm

theorem pair_difference_encode {n : ℕ} (v : Fin n → Fin 7) :
    encode n (project 0 ∘ v) - encode n (project 1 ∘ v) = encode n (delta ∘ v) :=
  (encode_sub n (project 0 ∘ v) (project 1 ∘ v)).symm

theorem projection_card_exact {n : ℕ} (w : Fin n → Fin 7) (j : Fin 3) :
    ((pairSet w).image (pairProjection j)).card = (projectionWords w j).card := by
  classical
  have h : (pairSet w).image (pairProjection j) = (projectionWords w j).image (encode n) := by
    unfold pairSet projectionWords
    rw [image_image, image_image]
    congr 1
    funext v
    exact pair_projection_encode v.val j
  rw [h, card_image_of_injOn]
  intro u hu v hv he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact encode_injective_on _ _ _ (fun i => project_bounds j (x.val i))
    (fun i => project_bounds j (y.val i)) he

theorem difference_card_exact {n : ℕ} (w : Fin n → Fin 7) :
    ((pairSet w).image (fun p => p.1 - p.2)).card = (differenceWords w).card := by
  classical
  have h : (pairSet w).image (fun p => p.1 - p.2) = (differenceWords w).image (encode n) := by
    unfold pairSet differenceWords
    rw [image_image, image_image]
    congr 1
    funext v
    exact pair_difference_encode v.val
  rw [h, card_image_of_injOn]
  intro u hu v hv he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact encode_injective_on _ _ _ (fun i => delta_bounds (x.val i))
    (fun i => delta_bounds (y.val i)) he

/-- Actual finite integer pair sets with arbitrarily large distinct difference
counts and every one of the three strict projection log bounds. -/
theorem scalar_card_gap (B : ℝ) :
    ∃ G : Finset (ℤ × ℤ),
      B < Real.log ((G.image (fun p => p.1 - p.2)).card : ℝ) ∧
      ∀ j : Fin 3, (1778988 : ℝ)/1000000 * Real.log ((G.image (pairProjection j)).card : ℝ) <
        Real.log ((G.image (fun p => p.1 - p.2)).card : ℝ) := by
  obtain ⟨n, hn⟩ := (eventual_vector_card_gap B).exists
  obtain ⟨w, hw, hB, h⟩ := hn
  refine ⟨pairSet w, ?_, fun j => ?_⟩
  · rw [difference_card_exact]
    exact hB
  · rw [projection_card_exact, difference_card_exact]
    exact h j

/-- An unbounded sequence of actual integer pair sets with all three projection
cardinalities strictly below D^(1/1.778988), where D is the distinct difference
cardinality. This is a precise finite exponent endpoint, not an all-n asymptotic. -/
theorem scalar_card_power (K : ℕ) :
    ∃ G : Finset (ℤ × ℤ), K < (G.image (fun p => p.1-p.2)).card ∧
      ∀ j : Fin 3, ((G.image (pairProjection j)).card : ℝ) <
        ((G.image (fun p => p.1-p.2)).card : ℝ)^((1000000 : ℝ)/1778988) := by
  obtain ⟨G, hB, hg⟩ := scalar_card_gap (Real.log ((K+1:ℕ):ℝ))
  let D := (G.image (fun p => p.1-p.2)).card
  change Real.log ((K+1:ℕ):ℝ) < Real.log (D:ℝ) at hB
  have h0 : 0 < D := by
    by_contra h
    have hD : D = 0 := Nat.eq_zero_of_not_pos h
    rw [hD] at hB
    simp only [Nat.cast_zero, Real.log_zero] at hB
    have hK : (1:ℝ) ≤ ((K+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le K)
    exact (Real.log_nonneg hK).not_gt hB
  have hD : 0 < (D:ℝ) := by exact_mod_cast h0
  have hlarge : K+1 < D := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity : (0:ℝ) < ((K+1:ℕ):ℝ)) hD).mp hB
  refine ⟨G, by change K < D; omega, fun j => ?_⟩
  let P := (G.image (pairProjection j)).card
  change (P:ℝ) < (D:ℝ)^((1000000:ℝ)/1778988)
  by_cases hP : P=0
  · rw [hP, Nat.cast_zero]
    exact Real.rpow_pos_of_pos hD _
  have hPpos : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hP
  apply (Real.log_lt_log_iff hPpos (Real.rpow_pos_of_pos hD _)).mp
  rw [Real.log_rpow hD]
  have hj := hg j
  change (1778988:ℝ)/1000000*Real.log (P:ℝ) < Real.log (D:ℝ) at hj
  linarith only [hj]

private theorem nat_pow_of_rpow_bound (P D a b : ℕ) (ha : 0 < a) (hD : 0 < D)
    (h : (P:ℝ) < (D:ℝ)^((b:ℝ)/(a:ℝ))) : P^a < D^b := by
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have hapos : 0 < (a:ℝ) := by exact_mod_cast ha
  by_cases hp : P = 0
  · rw [hp, zero_pow (Nat.ne_of_gt ha)]
    exact Nat.pow_pos hD
  have hPpos : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hl := Real.log_lt_log hPpos h
  rw [Real.log_rpow hDpos] at hl
  have hscaled := mul_lt_mul_of_pos_left hl hapos
  have he : (a:ℝ) * ((b:ℝ)/(a:ℝ) * Real.log (D:ℝ)) =
      (b:ℝ)*Real.log (D:ℝ) := by
    field_simp
  rw [he] at hscaled
  have hpow : Real.log ((P:ℝ)^a) < Real.log ((D:ℝ)^b) := by
    rw [Real.log_pow, Real.log_pow]
    exact hscaled
  exact_mod_cast (Real.log_lt_log_iff (pow_pos hPpos _) (pow_pos hDpos _)).mp hpow

/-- The same strict exponent as a purely integral inequality. -/
theorem scalar_card_integer_power (K : ℕ) :
    ∃ G : Finset (ℤ × ℤ), K < (G.image (fun p => p.1-p.2)).card ∧
      ∀ j : Fin 3, (G.image (pairProjection j)).card ^ 1778988 <
        (G.image (fun p => p.1-p.2)).card ^ 1000000 := by
  obtain ⟨G, hDlarge, h⟩ := scalar_card_power K
  refine ⟨G, hDlarge, fun j => ?_⟩
  exact nat_pow_of_rpow_bound _ _ 1778988 1000000 (by norm_num)
    ((Nat.zero_le K).trans_lt hDlarge) (h j)

#print axioms scalar_card_integer_power
#print axioms scalar_card_power
#print axioms encode_add
#print axioms encode_sub
#print axioms encode_injective_on
#print axioms unbounded_digits_collision
#print axioms project_bounds
#print axioms delta_bounds
#print axioms pair_projection_encode
#print axioms pair_difference_encode
#print axioms projection_card_exact
#print axioms difference_card_exact
#print axioms scalar_card_gap

end LemmScalarAmplification
