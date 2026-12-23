module
public import Cubic
@[expose] public section
namespace Piles

def upperBlock (k : ℕ) : ℤ := 2*((k:ℤ)+1)*(k*tri k+(k:ℤ)^2/4-1)+1

theorem sufficient (k : ℕ) (hk : 2 ≤ k) : Uniform k (upperBlock k) := by
  have h0 : 0 < k := by omega
  have hp : (1:ℤ) ≤ tri k := by
    rw [tri_eq]
    have h := Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
    omega
  have hk' : (2:ℤ) ≤ k := by omega
  have h1 : (1:ℤ) ≤ k*tri k+(k:ℤ)^2/4-1 := by
    have ha := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg k)
    have := sq_nonneg (k:ℤ)
    omega
  have hB : (k:ℤ) ≤ upperBlock k := by
    unfold upperBlock
    linarith only [hk',mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*((k:ℤ)+1) by positivity)]
  rw [uniform_iff k h0 _ hB]
  intro B hB' r _ hw
  have hb := mul_le_mul_of_nonneg_left hB' (Int.natCast_nonneg k)
  unfold upperBlock at hb
  unfold window at hw
  exfalso
  linarith only [hb,hw,hk',hp,Int.natCast_nonneg (rootCeil r)]

/-- Existence and two explicit sides for the same least uniform block index.
The upper side is quartic, the lower side is cubic. -/
theorem threshold_bracket (k : ℕ) (hk : 131 ≤ k) :
    ∃ b : ℤ, IsLeast {a : ℤ | Uniform k a} b ∧
      (↑((k-3)/2) : ℤ)^3 < 64*b ∧ b ≤ upperBlock k := by
  classical
  have h2 : 2 ≤ k := by omega
  have hu := sufficient k h2
  have hp : 0 ≤ upperBlock k := by have := uniform_lower k h2 hu; omega
  have he : ∃ a : ℕ, Uniform k a := ⟨(upperBlock k).toNat,by rwa [Int.toNat_of_nonneg hp]⟩
  have hs : Uniform k (Nat.find he) := Nat.find_spec he
  have least (a : ℤ) (ha : Uniform k a) : (Nat.find he : ℤ) ≤ a := by
    have hn : 0 ≤ a := by have := uniform_lower k h2 ha; omega
    have hm := Nat.find_min' he (m := a.toNat) (by rwa [Int.toNat_of_nonneg hn])
    omega
  exact ⟨Nat.find he,⟨hs,fun a ha => least a ha⟩,cubic_lower k hk hs,least _ hu⟩

#print axioms sufficient
#print axioms threshold_bracket
end Piles
