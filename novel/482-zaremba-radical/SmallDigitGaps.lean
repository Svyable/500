module

public import SmallDigitAdvance

@[expose] public section

namespace ProofAtlas500.SmallDigitGaps
open ProofAtlas500.Zaremba ProofAtlas500.SmallDigitTowers
open ProofAtlas500.SmallDigitAdvance ZarembaConjecture

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem seed_7_31 : Stable 3 (7^31) := by
  exact ⟨2,2,[2,3,3,2,3,1,3,2,1,1,1,1,2,3,3,2,3,1,2,1,2,1,2,3,1,3,3,2,1,1,3,1,2,2,1,3,1,1,2,2,3,3,2,2,1,3,1,1,2,2,3,1,3,1,1,3,3,1,3,1,2,1,1,1,1,1,2,1,1,3,2,1,2,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_33 : Stable 3 (7^33) := by
  exact ⟨2,2,[2,3,3,1,1,1,1,1,1,1,2,3,1,3,3,2,1,3,1,1,3,2,3,1,3,2,2,2,2,1,2,3,1,1,2,1,2,1,2,1,2,2,2,1,2,1,1,2,1,2,2,1,1,2,2,2,3,1,2,2,1,1,1,1,1,2,1,3,1,1,2,1,2,1,3,1,1,1,1,1,2,3,3,1,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_27 : Stable 3 (11^27) := by
  exact ⟨2,2,[3,1,2,2,2,2,1,1,1,1,2,3,2,2,2,3,1,1,2,1,2,2,3,2,1,2,2,2,3,2,2,1,1,1,1,3,1,1,2,3,2,1,2,1,1,2,3,2,1,1,3,1,2,3,1,3,1,1,1,2,3,1,1,1,2,1,1,1,2,3,2,1,3,1,2,1,2,1,3,2,2,1,1,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem stable_7_gaps (c : ℕ) (hc : 3≤c) (hm : c≤33) (ho : c%2=1) :
    Stable 3 (7^c) := by
  by_cases h : c≤29
  · exact stable_7_expanded c hc (by omega) ho
  · have hnew : c=31 ∨ c=33 := by omega
    rcases hnew with rfl | rfl
    · exact seed_7_31
    · exact seed_7_33

theorem towers_7_gaps (c j : ℕ) (hc : c%2=1) (hm : c≤33) :
    Bound (7^(c*2^j)) 3 := by
  by_cases h : c≤29
  · exact towers_7_expanded c j hc (by omega)
  · rw [pow_mul]
    exact ((stable_7_gaps c (by omega) hm hc).tower j).bound

theorem minimax_7_gaps (c j : ℕ) (hc : c%2=1) (hm : c≤33) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_7_gaps c j hc hm)

theorem mixed_7_gaps (c j a : ℕ) (hc : 3≤c) (hm : c≤33) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*7^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (7^c) (stable_7_gaps c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

theorem stable_11_gaps (c : ℕ) (hc : 3≤c) (hm : c≤27) (ho : c%2=1) :
    Stable 3 (11^c) := by
  by_cases h : c≤25
  · exact stable_11_expanded c hc (by omega) ho
  · have hnew : c=27 := by omega
    subst c
    exact seed_11_27

theorem towers_11_gaps (c j : ℕ) (hc : c%2=1) (hm : c≤27) :
    Bound (11^(c*2^j)) 3 := by
  by_cases h : c≤25
  · exact towers_11_expanded c j hc (by omega)
  · rw [pow_mul]
    exact ((stable_11_gaps c (by omega) hm hc).tower j).bound

theorem minimax_11_gaps (c j : ℕ) (hc : c%2=1) (hm : c≤27) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_11_gaps c j hc hm)

theorem mixed_11_gaps (c j a : ℕ) (hc : 3≤c) (hm : c≤27) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*11^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (11^c) (stable_11_gaps c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

/-- Decompose any positive exponent into an odd part and a power of two. -/
theorem odd_part_exists (n : ℕ) (hn : 0<n) :
    ∃ c j : ℕ, c%2=1 ∧ c≤n ∧ n=c*2^j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=1
    · exact ⟨n,0,h,le_rfl,by simp⟩
    · have hp : 0<n/2 := by omega
      obtain ⟨c,j,ho,hc,he⟩ := ih (n/2) (by omega) hp
      refine ⟨c,j+1,ho,by omega,?_⟩
      rw [pow_succ,←mul_assoc,←he]
      omega

theorem seven_first_34 (n : ℕ) (hn : 0<n) (hm : n≤34) :
    minmaxPartialQuotient (7^n) ≤ 3 := by
  obtain ⟨c,j,ho,hc,he⟩ := odd_part_exists n hn
  rw [he]
  exact minimax_7_gaps c j ho (by omega)

theorem eleven_first_28 (n : ℕ) (hn : 0<n) (hm : n≤28) :
    minmaxPartialQuotient (11^n) ≤ 3 := by
  obtain ⟨c,j,ho,hc,he⟩ := odd_part_exists n hn
  rw [he]
  exact minimax_11_gaps c j ho (by omega)

end ProofAtlas500.SmallDigitGaps
