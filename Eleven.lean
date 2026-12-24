module
public import Power
public import Bracket
@[expose] public section
namespace Piles

/-- Round the cube root up, retaining the minimum spacing of eight. -/
theorem rounded (k : ℕ) (hk : 131 ≤ k) :
    ∃ m : ℤ, 8 ≤ m ∧ (k:ℤ) ≤ m^3 ∧ m^3 ≤ 8*k := by
  have h : ∃ r : ℕ, 8 ≤ r ∧ k ≤ r^3 := by
    refine ⟨k,by omega,?_⟩
    have hh : 1 ≤ k^2 := by nlinarith
    linarith only [Nat.mul_le_mul_left k hh]
  let r := Nat.find h
  have hr : 8 ≤ r ∧ k ≤ r^3 := Nat.find_spec h
  have h8 : (8:ℤ) ≤ r := by omega
  refine ⟨r,h8,by exact_mod_cast hr.2,?_⟩
  by_cases he : r = 8
  · rw [he]; norm_num; omega
  have prior : (r-1)^3 < k := by
    by_contra! bad
    have hh : r ≤ r-1 := Nat.find_min' h ⟨by omega,bad⟩
    omega
  have ht : ((r:ℤ)-1)^3 < k := by
    have e : (r:ℤ)-1 = ((r-1:ℕ):ℤ) := by omega
    rw [e]
    exact_mod_cast prior
  have hh := pow_le_pow_left₀ (Int.natCast_nonneg r)
    (show (r:ℤ) ≤ 2*((r:ℤ)-1) by omega) 3
  linarith only [ht,hh]

/-- Same least threshold on both sides. Taking cube roots gives the
upper exponent 11/3 for square pile counts, with k the side length. -/
theorem eleven_thirds (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧
      (↑((k-3)/2) : ℤ)^3 < 64*b ∧ b^3 ≤ 2^42*(k:ℤ)^11 := by
  obtain ⟨b,hb,low,_⟩ := threshold_bracket k hk
  obtain ⟨m,hm,hk3,hm3⟩ := rounded k hk
  have h2 : 2 ≤ k := by omega
  have ht := hb.2 (show 4096*(k:ℤ)^3*m^2 ∈ {a : ℤ | Uniform k a} from
    slice_uniform k h2 m hm hk3)
  have bp : 0 ≤ b := by have := uniform_lower k h2 hb.1; omega
  refine ⟨b,hb,low,(pow_le_pow_left₀ bp ht 3).trans ?_⟩
  have mp : 0 ≤ m := by omega
  have sqBound := pow_le_pow_left₀ (show 0 ≤ m^3 by positivity) hm3 2
  calc
    _ = (4096:ℤ)^3 * (k:ℤ)^9 * (m^3)^2 := by ring
    _ ≤ (4096:ℤ)^3 * (k:ℤ)^9 * (8*k : ℤ)^2 :=
      mul_le_mul_of_nonneg_left sqBound (by positivity)
    _ = _ := by ring

#print axioms eleven_thirds
end Piles
