module

public import Zaremba
public import FCBridge

@[expose] public section

namespace ProofAtlas500.SmallDigitTowers
open ProofAtlas500.Zaremba

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem seed_7_2 : Stable 3 (7^2) := by
  exact ⟨2,2,[1,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_3 : Stable 3 (7^3) := by
  exact ⟨2,2,[1,3,1,2,1,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_5 : Stable 3 (7^5) := by
  exact ⟨2,2,[1,3,1,1,3,1,1,3,2,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_7 : Stable 3 (7^7) := by
  exact ⟨2,2,[1,3,1,3,2,3,1,1,1,1,1,1,3,1,1,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_9 : Stable 3 (7^9) := by
  exact ⟨2,2,[1,2,3,3,3,2,1,1,3,2,1,1,1,1,2,2,1,1,2,3,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_11 : Stable 3 (7^11) := by
  exact ⟨2,2,[3,2,1,3,1,2,3,1,2,1,2,2,1,2,3,3,1,3,2,3,2,1,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_13 : Stable 3 (7^13) := by
  exact ⟨2,2,[2,1,2,1,1,1,2,3,1,1,3,1,3,2,1,1,1,2,1,3,1,1,3,1,1,1,3,3,1,1,1,1,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_15 : Stable 3 (7^15) := by
  exact ⟨2,2,[1,3,2,1,1,2,1,2,1,2,1,3,2,2,1,1,1,1,2,2,1,3,2,3,1,2,1,2,2,1,1,3,1,2,3,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_17 : Stable 3 (7^17) := by
  exact ⟨2,2,[2,2,3,2,1,2,3,2,1,2,3,1,3,1,3,3,3,2,3,1,2,1,3,1,1,2,3,1,1,3,1,1,1,2,2,1,1,3,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_19 : Stable 3 (7^19) := by
  exact ⟨2,2,[1,3,3,3,2,1,1,3,2,1,2,1,1,2,2,2,1,3,3,1,2,1,3,1,2,1,2,1,1,1,1,2,1,1,2,1,1,3,3,1,2,1,1,2,3,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_21 : Stable 3 (7^21) := by
  exact ⟨2,2,[1,3,1,2,3,2,1,1,2,1,1,2,1,2,2,2,1,3,2,3,2,1,1,3,2,2,1,2,3,2,1,3,2,2,1,2,2,1,1,1,1,2,1,3,3,2,3,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_23 : Stable 3 (7^23) := by
  exact ⟨2,2,[3,1,2,3,1,2,2,2,1,1,2,1,3,1,2,1,3,1,3,3,1,1,3,3,1,1,1,2,1,2,1,1,3,3,2,2,1,1,1,1,2,1,1,1,3,1,1,2,2,1,1,2,1,3,2,1,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_25 : Stable 3 (7^25) := by
  exact ⟨2,2,[3,1,3,3,1,2,1,3,1,1,2,2,1,3,2,2,3,3,1,1,3,3,1,2,1,3,2,1,1,2,2,1,1,2,2,2,2,3,2,1,2,1,1,1,1,1,1,1,2,1,2,2,3,2,1,3,2,2,1,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_2 : Stable 3 (11^2) := by
  exact ⟨2,2,[1,1,1,2,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_3 : Stable 3 (11^3) := by
  exact ⟨2,2,[1,3,1,1,1,3,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_5 : Stable 3 (11^5) := by
  exact ⟨2,2,[1,3,1,2,2,2,2,2,2,1,1,1,1,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_7 : Stable 3 (11^7) := by
  exact ⟨2,2,[3,3,2,1,3,2,2,2,1,1,1,3,1,2,1,2,2,1,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_9 : Stable 3 (11^9) := by
  exact ⟨2,2,[3,3,1,1,2,2,1,3,1,2,2,1,1,1,1,1,1,1,2,2,1,1,1,3,1,1,1,3,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_11 : Stable 3 (11^11) := by
  exact ⟨2,2,[2,1,1,3,3,3,1,2,3,1,1,2,3,1,1,2,3,3,1,1,1,1,3,1,2,1,1,2,2,1,2,2,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_13 : Stable 3 (11^13) := by
  exact ⟨2,2,[1,1,1,3,1,1,2,2,2,3,3,1,1,3,2,2,3,1,2,2,3,3,1,2,1,1,2,2,2,1,2,1,1,1,1,1,1,3,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_15 : Stable 3 (11^15) := by
  exact ⟨2,2,[3,2,3,1,1,3,3,2,1,3,3,1,2,1,2,1,1,1,2,2,1,3,1,1,2,2,1,3,2,1,3,2,1,3,3,2,1,2,2,1,1,1,2,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_17 : Stable 3 (11^17) := by
  exact ⟨2,2,[2,3,1,3,1,1,2,3,2,3,1,3,3,2,1,3,1,1,1,1,2,2,3,2,1,1,1,2,2,1,1,1,2,2,1,2,2,1,2,1,1,1,2,1,2,1,1,2,3,2,1,1,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem stable_7_odd (c : ℕ) (hc : 3≤c) (hm : c≤25) (ho : c%2=1) :
    Stable 3 (7^c) := by
  have h : c=3 ∨ c=5 ∨ c=7 ∨ c=9 ∨ c=11 ∨ c=13 ∨ c=15 ∨ c=17 ∨ c=19 ∨ c=21 ∨ c=23 ∨ c=25 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_7_3
  · exact seed_7_5
  · exact seed_7_7
  · exact seed_7_9
  · exact seed_7_11
  · exact seed_7_13
  · exact seed_7_15
  · exact seed_7_17
  · exact seed_7_19
  · exact seed_7_21
  · exact seed_7_23
  · exact seed_7_25

theorem base_7 : Bound 7 3 := by
  exact fromWord (w := [3]) (b := 2)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- Covers every exponent with odd part at most 25. -/
theorem towers_7_three (c j : ℕ) (hc : c%2=1) (hm : c≤25) :
    Bound (7^(c*2^j)) 3 := by
  by_cases h : c=1
  · subst c
    cases j with
    | zero => simpa using base_7
    | succ j =>
      rw [one_mul,pow_succ',pow_mul]
      exact (seed_7_2.tower j).bound
  · rw [pow_mul]
    exact ((stable_7_odd c (by omega) hm hc).tower j).bound

theorem stable_11_odd (c : ℕ) (hc : 3≤c) (hm : c≤17) (ho : c%2=1) :
    Stable 3 (11^c) := by
  have h : c=3 ∨ c=5 ∨ c=7 ∨ c=9 ∨ c=11 ∨ c=13 ∨ c=15 ∨ c=17 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_11_3
  · exact seed_11_5
  · exact seed_11_7
  · exact seed_11_9
  · exact seed_11_11
  · exact seed_11_13
  · exact seed_11_15
  · exact seed_11_17

theorem base_11 : Bound 11 3 := by
  exact fromWord (w := [3,1]) (b := 2)
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- Covers every exponent with odd part at most 17. -/
theorem towers_11_three (c j : ℕ) (hc : c%2=1) (hm : c≤17) :
    Bound (11^(c*2^j)) 3 := by
  by_cases h : c=1
  · subst c
    cases j with
    | zero => simpa using base_11
    | succ j =>
      rw [one_mul,pow_succ',pow_mul]
      exact (seed_11_2.tower j).bound
  · rw [pow_mul]
    exact ((stable_11_odd c (by omega) hm hc).tower j).bound

/-- Repeatedly fold from an already stable seed. -/
def extend (q : ℕ) (zs : List ℕ) : ℕ :=
  zs.foldl (fun x z => z*x^2) q

theorem stable_extend {k q : ℕ} (h : Stable k q) (zs : List ℕ)
    (hz : ∀ z∈zs, 1≤z ∧ z≤k+1) : Stable k (extend q zs) := by
  induction zs generalizing q with
  | nil => exact h
  | cons z zs ih =>
    have hgood := hz z (by simp)
    exact ih (h.fold hgood.1 hgood.2) (fun x hx => hz x (List.mem_cons_of_mem _ hx))

theorem seven_mixed_three (c j : ℕ) (hc : 3≤c) (hm : c≤25) (ho : c%2=1)
    (zs : List ℕ) (hz : ∀ z∈zs, 1≤z ∧ z≤4) :
    Bound (extend (7^(c*2^j)) zs) 3 := by
  have h : Stable 3 (7^(c*2^j)) := by
    rw [pow_mul]
    exact (stable_7_odd c hc hm ho).tower j
  exact (stable_extend h zs hz).bound

theorem eleven_mixed_three (c j : ℕ) (hc : 3≤c) (hm : c≤17) (ho : c%2=1)
    (zs : List ℕ) (hz : ∀ z∈zs, 1≤z ∧ z≤4) :
    Bound (extend (11^(c*2^j)) zs) 3 := by
  have h : Stable 3 (11^(c*2^j)) := by
    rw [pow_mul]
    exact (stable_11_odd c hc hm ho).tower j
  exact (stable_extend h zs hz).bound

open ZarembaConjecture

private theorem same (q a : ℕ) : partialQuotients q a = quotients q a := by
  induction a using Nat.strong_induction_on generalizing q with
  | ind a ih =>
    cases a with
    | zero => rw [partialQuotients, quotients, ite_eq_left rfl]
    | succ a =>
      rw [partialQuotients, quotients, ite_eq_right (Nat.succ_ne_zero _),
        ih _ (Nat.mod_lt _ (Nat.succ_pos _))]

/-- Exact bridge to the existing Formal Conjectures minimax convention. -/
theorem bound_minimax {q k : ℕ} (hq : 2≤q) (h : Bound q k) :
    minmaxPartialQuotient q ≤ k := by
  apply (minmax_le_iff hq).mpr
  simpa only [Bound,same] using h

theorem seven_minimax_three (c j : ℕ) (hc : c%2=1) (hm : c≤25) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_7_three c j hc hm)

theorem eleven_minimax_three (c j : ℕ) (hc : c%2=1) (hm : c≤17) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_11_three c j hc hm)

end ProofAtlas500.SmallDigitTowers
