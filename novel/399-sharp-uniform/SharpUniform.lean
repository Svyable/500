module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace TrifferenceSharp

def cap : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | 4 => 9
  | 5 => 12
  | 6 => 14
  | 7 => 21
  | 8 => 31
  | 9 => 46
  | 10 => 69
  | 11 => 103
  | 12 => 154
  | 13 => 231
  | 14 => 341
  | 15 => 498
  | 16 => 720
  | 17 => 1052
  | 18 => 1551
  | 19 => 2297
  | _ => 0

def μ (n m : Nat) : ℚ := m * (2 / 3 : ℚ) ^ n

def objective (n m : Nat) : ℚ := n * μ n m ^ 2 + (98 / 9 : ℚ) * μ n m

theorem finite_guard (n : Fin 20) : objective n (cap n) ≤ 32 := by
  fin_cases n <;> norm_num [objective, μ, cap]

theorem finite_strict_guard (n : Fin 20) (hn : n.val ≠ 4) :
    objective n (cap n) < 32 := by
  fin_cases n <;> norm_num [objective, μ, cap] at *

theorem coefficient_attained : objective 4 9 = 32 := by norm_num [objective, μ]

lemma objective_mono {n a b : Nat} (h : a ≤ b) :
    objective n a ≤ objective n b := by
  have hμ : μ n a ≤ μ n b := by
    unfold μ
    gcongr
  have ha : 0 ≤ μ n a := by unfold μ; positivity
  have hb : 0 ≤ μ n b := ha.trans hμ
  have hsq : μ n a ^ 2 ≤ μ n b ^ 2 := by
    gcongr
  unfold objective
  gcongr

/-- An extremal-size sequence satisfying the one-step shortening bound,
the small guards outside 6--13, and one six-coordinate bound. -/
theorem cap_of_shortening (T : Nat → Nat)
    (step : ∀ n, 2 * T (n + 1) ≤ 3 * T n)
    (small : ∀ n, n < 6 → T n ≤ cap n)
    (six : T 6 ≤ 14)
    (upperMiddle : ∀ n, 14 ≤ n → n < 20 → T n ≤ cap n)
    (n : Nat) (hn : n < 20) : T n ≤ cap n := by
  have h7 : T 7 ≤ 21 := by have h := step 6; norm_num at h; omega
  have h8 : T 8 ≤ 31 := by have h := step 7; norm_num at h; omega
  have h9 : T 9 ≤ 46 := by have h := step 8; norm_num at h; omega
  have h10 : T 10 ≤ 69 := by have h := step 9; norm_num at h; omega
  have h11 : T 11 ≤ 103 := by have h := step 10; norm_num at h; omega
  have h12 : T 12 ≤ 154 := by have h := step 11; norm_num at h; omega
  have h13 : T 13 ≤ 231 := by have h := step 12; norm_num at h; omega
  interval_cases n <;> first | exact small _ (by decide) | assumption | exact upperMiddle _ (by decide) (by decide)

/-- The sharp coefficient follows once the separately stated size and
tail inputs are certified on the same extremal sequence. -/
theorem sharp_uniform (T : Nat → Nat)
    (step : ∀ n, 2 * T (n + 1) ≤ 3 * T n)
    (small : ∀ n, n < 6 → T n ≤ cap n)
    (six : T 6 ≤ 14)
    (upperMiddle : ∀ n, 14 ≤ n → n < 20 → T n ≤ cap n)
    (tail : ∀ n : Nat, 20 ≤ n → (n : ℚ) * μ n (T n) ^ 2 + 12 * μ n (T n) ≤ 32)
    (n : Nat) : objective n (T n) ≤ 32 := by
  by_cases hn : n < 20
  · exact (objective_mono (cap_of_shortening T step small six upperMiddle n hn)).trans
      (finite_guard ⟨n, hn⟩)
  · have ht := tail n (by omega)
    have hμ : 0 ≤ μ n (T n) := by unfold μ; positivity
    unfold objective
    linarith

end TrifferenceSharp

#print axioms TrifferenceSharp.finite_guard
#print axioms TrifferenceSharp.finite_strict_guard
#print axioms TrifferenceSharp.coefficient_attained
#print axioms TrifferenceSharp.cap_of_shortening
#print axioms TrifferenceSharp.sharp_uniform
