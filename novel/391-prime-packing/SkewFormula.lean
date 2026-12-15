import SkewLower
import SkewUpper
import Fifths
import FixedOptimum

namespace PrimePatterns.Selection.Skew
open Finset

theorem upper {d l k p q : ℕ} (hd : 0 < d) (hl : Nat.Prime l) (nd : ¬ l ∣ d)
    (le : l ≤ 5*k+7) (hw : Witness (skew d) p q) :
    (5*k+3)*p < (2*k+1)*q := by
  obtain ⟨W,ha,cost⟩ := hw
  have holes (x) (hx : x ∈ W) : ∃ i ≤ 5*k+6, x+d*i ∉ W := by
    obtain ⟨r,_,small,miss,_⟩ := short_run hl nd ha x hx
    exact ⟨r,by omega,miss⟩
  obtain ⟨D,hD,avoid,price⟩ := delete hd W holes
  have h := cost _ sdiff_subset avoid
  rw [Finset.sdiff_sdiff_eq_self hD] at h
  have h1 := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 5*k+3)
  rw [← Nat.mul_assoc,Nat.mul_left_comm _ q] at h1
  have h2 := h1.trans_le (Nat.mul_le_mul_left q price)
  rw [Nat.mul_left_comm q,← Nat.mul_assoc (2*k+1)] at h2
  exact Nat.lt_of_mul_lt_mul_right h2

theorem missing {d : ℕ} (hd : 0 < d) : ∃ l, Nat.Prime l ∧ ¬ l ∣ d := by
  obtain ⟨l,bound,hl⟩ := Nat.exists_infinite_primes (d+1)
  exact ⟨l,hl,fun h => (show d < l from bound).not_ge (Nat.le_of_dvd hd h)⟩

def first {d : ℕ} (hd : 0 < d) := Nat.find (missing hd)
def level {d : ℕ} (hd : 0 < d) := (first hd - 3)/5

theorem bounds {d : ℕ} (hd : 0 < d) (even : 2 ∣ d) :
    (∀ l ≤ 5*level hd+2, Nat.Prime l → l ∣ d) ∧ first hd ≤ 5*level hd+7 := by
  have sp : Nat.Prime (first hd) ∧ ¬ first hd ∣ d := Nat.find_spec (missing hd)
  have lo := sp.1.two_le
  have ne : first hd ≠ 2 := fun h => sp.2 (h.symm ▸ even)
  unfold level
  refine ⟨?_,by omega⟩
  intro l hl prime
  by_contra nd
  have h : l < first hd := by omega
  exact Nat.find_min (missing hd) h ⟨prime,nd⟩

/-- The sharp cutoff is determined by the first prime absent from d. -/
theorem fixed_iff {d p q : ℕ} (hd : 0 < d) (even : 2 ∣ d)
    (hp : 0 < p) (hq : 0 < q) (e : ℕ → ℕ)
    (growth : ∀ b, ∃ L, ∀ j ≥ L, b ≤ e j) :
    Achievable (skew d) p q e ↔ (5*level hd+3)*p < (2*level hd+1)*q := by
  obtain ⟨div,le⟩ := bounds hd even
  have sp : Nat.Prime (first hd) ∧ ¬ first hd ∣ d := Nat.find_spec (missing hd)
  refine ⟨?_,fun h => lower hd hq div h e growth⟩
  intro h
  exact upper hd sp.1 sp.2 le (extract_witness (by simp [skew])
    (show d ∈ skew d by simp [skew]) hd hp h)

/-- The extremizer attains exactly the numerator in the formula. -/
theorem optimal_hook {d : ℕ} (hd : 0 < d) (even : 2 ∣ d) :
    let k := level hd
    let H := hook d (5*k+2)
    Admissible H ∧ H.card = 5*k+3 ∧ MinimumLoss (skew d) H (2*k+1) := by
  intro k H
  obtain ⟨div,le⟩ := bounds hd even
  have ha : Admissible H := hook_admissible hd (by omega : 0 < 5*k+2) div
  have cnt : H.card = 5*k+3 := hook_card hd _
  refine ⟨ha,cnt,?_,fun B _ hn => hook_cost hd k hn⟩
  have sp : Nat.Prime (first hd) ∧ ¬ first hd ∣ d := Nat.find_spec (missing hd)
  have holes (x) (hx : x ∈ H) : ∃ i ≤ 5*k+6, x+d*i ∉ H := by
    obtain ⟨r,_,small,miss,_⟩ := short_run sp.1 sp.2 ha x hx
    exact ⟨r,by unfold k; omega,miss⟩
  obtain ⟨D,hD,avoid,price⟩ := delete hd H holes
  refine ⟨H \ D,sdiff_subset,avoid,?_⟩
  have lo : 2*k+1 ≤ (H \ (H \ D)).card := hook_cost hd k avoid
  rw [Finset.sdiff_sdiff_eq_self hD] at lo ⊢
  rw [cnt,Nat.mul_comm (2*k+1)] at price
  exact le_antisymm (Nat.le_of_mul_le_mul_left price (by omega)) lo

end PrimePatterns.Selection.Skew
