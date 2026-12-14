module

public import SmallDigitTowers

@[expose] public section

namespace ProofAtlas500.SmallDigitAdvance
open ProofAtlas500.Zaremba ProofAtlas500.SmallDigitTowers ZarembaConjecture

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem seed_11_19 : Stable 3 (11^19) := by
  exact ⟨2,2,[3,2,1,1,2,3,2,3,3,1,1,1,1,1,1,1,1,2,1,3,2,1,1,3,1,1,1,2,3,2,1,1,2,2,3,1,1,3,1,1,1,3,1,2,3,3,1,2,1,2,3,2,2,1,1,1,1,2,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_21 : Stable 3 (11^21) := by
  exact ⟨2,2,[1,1,1,2,1,1,2,1,1,1,3,1,1,2,3,1,1,1,1,1,1,2,1,2,2,1,3,2,1,3,1,1,1,3,2,3,1,2,1,1,2,1,2,1,3,1,1,3,1,2,2,3,2,3,2,2,1,3,1,2,2,3,2,1,3,3,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_23 : Stable 3 (11^23) := by
  exact ⟨2,2,[2,2,3,2,2,3,2,2,2,1,3,1,1,1,3,1,1,1,3,1,3,1,1,3,2,2,3,1,3,3,2,1,1,3,1,3,1,3,1,1,2,1,1,3,2,2,1,1,1,2,2,2,2,1,1,1,1,3,3,3,2,1,1,1,1,2,1,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_25 : Stable 3 (11^25) := by
  exact ⟨2,2,[2,1,2,1,1,2,3,2,1,3,3,2,3,3,2,2,1,3,1,1,1,2,1,1,1,2,1,1,1,3,3,3,1,1,1,2,1,2,3,1,3,1,2,1,3,3,2,2,1,3,1,2,1,1,2,3,1,3,2,3,1,1,1,2,1,1,2,1,1,3,3,3,2,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_27 : Stable 3 (7^27) := by
  exact ⟨2,2,[1,3,3,3,1,1,2,2,1,2,1,3,2,1,2,3,1,3,1,2,1,1,1,3,1,1,1,3,2,2,1,1,2,1,1,1,1,3,1,1,1,1,3,3,2,1,3,3,2,3,3,1,1,1,1,3,2,2,1,2,1,2,3,2,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_29 : Stable 3 (7^29) := by
  exact ⟨2,2,[2,1,3,2,1,1,3,3,2,1,1,1,3,2,3,2,1,3,1,1,1,1,1,1,1,1,1,2,1,3,1,2,1,1,1,1,2,1,3,1,1,3,1,1,3,1,2,3,2,1,1,2,3,3,2,2,1,1,3,1,1,3,2,3,3,1,2,1,3,2,2,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem stable_7_expanded (c : ℕ) (hc : 3≤c) (hm : c≤29) (ho : c%2=1) :
    Stable 3 (7^c) := by
  by_cases h : c≤25
  · exact stable_7_odd c hc h ho
  · have hnew : c=27 ∨ c=29 := by omega
    rcases hnew with rfl | rfl
    · exact seed_7_27
    · exact seed_7_29

theorem towers_7_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤29) :
    Bound (7^(c*2^j)) 3 := by
  by_cases h : c≤25
  · exact towers_7_three c j hc h
  · rw [pow_mul]
    exact ((stable_7_expanded c (by omega) hm hc).tower j).bound

theorem minimax_7_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤29) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_7_expanded c j hc hm)

theorem stable_11_expanded (c : ℕ) (hc : 3≤c) (hm : c≤25) (ho : c%2=1) :
    Stable 3 (11^c) := by
  by_cases h : c≤17
  · exact stable_11_odd c hc h ho
  · have hnew : c=19 ∨ c=21 ∨ c=23 ∨ c=25 := by omega
    rcases hnew with rfl | rfl | rfl | rfl
    · exact seed_11_19
    · exact seed_11_21
    · exact seed_11_23
    · exact seed_11_25

theorem towers_11_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤25) :
    Bound (11^(c*2^j)) 3 := by
  by_cases h : c≤17
  · exact towers_11_three c j hc h
  · rw [pow_mul]
    exact ((stable_11_expanded c (by omega) hm hc).tower j).bound

theorem minimax_11_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤25) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_11_expanded c j hc hm)

/-- Capacity for redundant binary digits in a chain of square folds. -/
def twistCap : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*twistCap j+2

theorem twistCap_formula (j : ℕ) : twistCap j = 2*(2^j-1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
    rw [twistCap,ih,pow_succ]
    omega

theorem twist_digit (C a : ℕ) (ha : a≤2*C+2) :
    ∃ b e : ℕ, b≤C ∧ e≤2 ∧ a=e+b*2 := by
  by_cases h : a≤2*C+1
  · exact ⟨a/2,a%2,by omega,by omega,by omega⟩
  · exact ⟨C,2,le_rfl,le_rfl,by omega⟩

/-- All twists in the entire redundant-digit interval are attainable.
The fold multipliers are 1, 2 and 4, so the digit bound stays three. -/
theorem stable_two_twist (q : ℕ) (h : Stable 3 q) (j a : ℕ)
    (ha : a≤twistCap j) : Stable 3 (2^a*q^(2^j)) := by
  induction j generalizing a with
  | zero =>
    have hz : a=0 := by simpa [twistCap] using ha
    subst a
    simpa using h
  | succ j ih =>
    obtain ⟨b,e,hb,he,hae⟩ := twist_digit (twistCap j) a (by simpa [twistCap] using ha)
    have hm : (2:ℕ)^e≤4 := by
      interval_cases e <;> decide
    have hs := (ih b hb).fold (z := 2^e) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) e)) (by omega : 2^e≤3+1)
    have hden : 2^e*(2^b*q^(2^j))^2=2^a*q^(2^(j+1)) := by
      calc
        _ = (2^e*(2^b)^2)*(q^(2^j))^2 := by rw [mul_pow,mul_assoc]
        _ = 2^(e+b*2)*q^(2^j*2) := by rw [pow_add,pow_mul,pow_mul]
        _ = 2^a*q^(2^(j+1)) := by rw [←hae,pow_succ (2:ℕ) j]
    rw [hden] at hs
    exact hs

theorem seven_two_twist (c j a : ℕ) (hc : 3≤c) (hm : c≤29) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*7^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (7^c) (stable_7_expanded c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

theorem eleven_two_twist (c j a : ℕ) (hc : 3≤c) (hm : c≤25) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*11^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (11^c) (stable_11_expanded c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound


theorem seed_7_31 : Stable 3 (7^31) := by
  exact ⟨2,2,[1,2,2,1,1,3,1,2,3,2,2,1,3,1,2,1,1,3,1,3,3,1,1,2,3,1,3,1,1,1,1,3,3,1,2,3,3,2,3,1,2,1,3,1,2,2,1,3,2,3,3,1,2,2,1,1,1,2,1,2,2,1,1,1,2,2,1,1,1,1,1,1,1,1,3,3,1,1,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_33 : Stable 3 (7^33) := by
  exact ⟨2,2,[1,2,2,3,2,1,1,3,1,2,3,2,2,1,2,1,1,2,2,3,2,3,1,1,2,1,1,2,2,1,1,1,2,3,1,3,3,1,2,2,1,3,2,3,2,3,1,1,1,1,2,1,1,1,3,2,3,3,3,2,1,3,3,1,2,3,1,3,1,1,2,1,1,1,2,1,3,1,3,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_35 : Stable 3 (7^35) := by
  exact ⟨2,2,[2,1,1,2,1,3,1,1,2,2,2,3,3,1,1,2,1,2,1,2,1,1,2,2,3,3,3,3,1,2,2,2,3,1,2,3,1,2,1,3,2,3,1,3,1,1,1,3,1,2,1,3,3,2,1,1,1,1,1,1,2,3,2,1,1,1,2,1,1,2,1,1,1,1,2,2,1,1,3,1,3,1,1,3,1,1,3,1,1,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_37 : Stable 3 (7^37) := by
  exact ⟨2,2,[3,1,1,3,3,2,1,3,1,2,3,2,1,2,1,1,3,2,2,1,2,1,1,1,3,2,2,2,1,3,1,2,2,2,3,1,1,1,1,2,1,3,2,1,2,1,3,3,2,1,1,1,1,3,1,3,1,1,2,2,3,1,2,1,1,1,1,1,3,1,2,2,2,3,3,1,3,1,2,1,2,3,1,1,1,1,2,2,1,1,1,2,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_27 : Stable 3 (11^27) := by
  exact ⟨2,2,[1,3,2,1,2,1,1,1,2,2,1,1,1,1,3,1,3,3,1,2,3,2,2,1,2,1,2,3,1,1,3,2,1,2,2,2,1,1,2,1,2,1,2,1,2,3,2,2,2,2,3,1,1,1,1,3,1,1,2,1,2,1,3,1,1,2,2,1,1,1,1,1,3,1,2,2,3,1,2,3,2,1,1,1,2,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem stable_7_extended (c : ℕ) (hc : 3 ≤ c) (ho : c%2=1) (hm : c ≤ 37) :
    Stable 3 (7^c) := by
  by_cases old : c ≤ 29
  · exact stable_7_expanded c hc old ho
  have cases' : c = 31 ∨ c = 33 ∨ c = 35 ∨ c = 37 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · exact seed_7_31
  · exact seed_7_33
  · exact seed_7_35
  · exact seed_7_37

theorem minimax_7_extended (c j : ℕ) (ho : c%2=1) (hm : c ≤ 37) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  by_cases old : c ≤ 29
  · exact minimax_7_expanded c j ho old
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  refine bound_minimax (by omega) ?_
  rw [pow_mul]
  exact ((stable_7_extended c (by omega) ho hm).tower j).bound

theorem twist_7_extended (c j a : ℕ) (hc : 3≤c) (ho : c%2=1) (hm : c ≤ 37)
    (ha : a≤2*(2^j-1)) : Bound (2^a*7^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (7^c) (stable_7_extended c hc ho hm) j a hcap
  simpa only [pow_mul] using hh.bound

theorem stable_11_extended (c : ℕ) (hc : 3 ≤ c) (ho : c%2=1) (hm : c ≤ 27) :
    Stable 3 (11^c) := by
  by_cases old : c ≤ 25
  · exact stable_11_expanded c hc old ho
  have cases' : c = 27 := by omega
  rcases cases' with rfl
  · exact seed_11_27

theorem minimax_11_extended (c j : ℕ) (ho : c%2=1) (hm : c ≤ 27) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  by_cases old : c ≤ 25
  · exact minimax_11_expanded c j ho old
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  refine bound_minimax (by omega) ?_
  rw [pow_mul]
  exact ((stable_11_extended c (by omega) ho hm).tower j).bound

theorem twist_11_extended (c j a : ℕ) (hc : 3≤c) (ho : c%2=1) (hm : c ≤ 27)
    (ha : a≤2*(2^j-1)) : Bound (2^a*11^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (11^c) (stable_11_extended c hc ho hm) j a hcap
  simpa only [pow_mul] using hh.bound

end ProofAtlas500.SmallDigitAdvance
