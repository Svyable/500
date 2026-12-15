import SkewFormula

namespace PrimePatterns.Selection.Skew
open Finset

/-- First level at which the strict tolerance can be met, assuming
that the requested fraction is below two fifths. -/
def needed (p q : ℕ) := if 3*p < q then 0 else (3*p-q)/(2*q-5*p)+1

theorem target {p q : ℕ} (lt : 5*p < 2*q) :
    (5*needed p q+3)*p < (2*needed p q+1)*q := by
  unfold needed
  split
  · omega
  have h := Nat.lt_mul_div_succ (3*p-q) (show 0 < 2*q-5*p by omega)
  rw [Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc] at h
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc 2,
    Nat.mul_comm ((3*p-q)/(2*q-5*p)+1) p,Nat.mul_comm ((3*p-q)/(2*q-5*p)+1) q]
  omega

theorem prev {p q k : ℕ} (hk : needed p q = k+1) :
    (2*k+1)*q ≤ (5*k+3)*p := by
  unfold needed at hk
  split at hk
  · omega
  have h := Nat.mul_div_le (3*p-q) (2*q-5*p)
  rw [Nat.succ.inj hk,Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc] at h
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc 5,
    Nat.mul_comm k p,Nat.mul_comm k q]
  omega

theorem even_of_witness {d p q : ℕ} (h : Witness (skew d) p q) : 2 ∣ d := by
  obtain ⟨W,adm,cost⟩ := h
  have hit : Contains W (skew d) := by
    by_contra avoid
    have := cost W (Subset.refl _) avoid
    simp at this
  obtain ⟨z,hz⟩ := hit
  obtain ⟨r,hr,miss⟩ := adm 2 (by decide)
  have := miss _ (hz 0 (by simp [skew]))
  have := miss _ (hz d (by simp [skew]))
  omega

/-- Inverse formula for every positive spacing. A tolerance below two
fifths works exactly on multiples of a single prime product. -/
theorem inverse {d p q : ℕ} (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ j ≥ L, b ≤ e j) :
    Achievable (skew d) p q e ↔
      5*p < 2*q ∧ ∀ l ≤ 5*needed p q+2, Nat.Prime l → l ∣ d := by
  constructor
  · intro h
    have hw := extract_witness (by simp [skew])
      (show d ∈ skew d by simp [skew]) hd hp h
    refine ⟨skew_upper hd hw,?_⟩
    intro l le hl
    cases hk : needed p q with
    | zero =>
      have := hl.two_le
      rw [show l = 2 by omega]
      exact even_of_witness hw
    | succ k =>
      by_contra nd
      have hle : l ≤ 5*k+7 := by omega
      exact (upper hd hl nd hle hw).not_ge (prev hk)
  rintro ⟨lt,div⟩
  exact lower hd hq div (target lt) e growth

example : needed 1 3 = 1 := by decide
example : needed 3 8 = 2 := by decide
example : needed 5 13 = 3 := by decide
example : needed 39 100 = 4 := by decide

end PrimePatterns.Selection.Skew
