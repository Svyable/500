import TripleEndpoint
import TripleThird

namespace PrimePatterns.Triples
open Finset PrimePatterns.Selection

theorem modulus_cases (a b : ℕ) : modulus a b % 3 = 0 ∨ modulus a b % 3 = 2 := by
  unfold modulus period
  split <;> omega

/-- For an admissible fixed triple, dilation can improve the set of
achievable tolerances precisely in the non-tiling case. -/
theorem dilation_gain {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (adm : Admissible (shape a b)) (e : ℕ → ℕ)
    (growth : ∀ k, ∃ L, ∀ n ≥ L, k ≤ e n) :
    (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ¬ Achievable (shape a b) p q e ∧
      ∃ d : ℕ, 0 < d ∧ Achievable (dilate d (shape a b)) p q e) ↔
      modulus a b % 3 = 2 := by
  constructor
  · rintro ⟨p,q,hp,hq,no,yes⟩
    rcases modulus_cases a b with h|h
    · have lt := (sharp ha hb hp hq e growth).mp yes
      let k := (modulus a b+2)/3
      have he : modulus a b = k*3 := by unfold k; omega
      have lt' : modulus a b*p < k*q := lt
      rw [he,Nat.mul_assoc] at lt'
      have h3 : 3*p < q := Nat.lt_of_mul_lt_mul_left lt'
      apply False.elim
      apply no
      refine amplify_witness hq ⟨_,adm,?_⟩ e growth
      intro B _ hn
      have hn' : ¬ shape a b ⊆ B := fun hs => hn ⟨0,fun x hx => by simpa using hs hx⟩
      have hl : 1 ≤ (shape a b \ B).card := card_pos.mpr (sdiff_nonempty.mpr hn')
      rw [shape_card ha hb,Nat.mul_comm p]
      exact h3.trans_le (Nat.le_mul_of_pos_right _ hl)
    exact h
  intro hr
  obtain ⟨p,q,D,hp,hq,hD,bad,good⟩ := strict_separation ha hb hr
  exact ⟨p,q,hp,hq,bad e,D,hD,good D hD (dvd_refl D) e growth⟩

theorem fixed_skew {d p q : ℕ} (hd : 0 < d) (even : 2 ∣ d) (res : d%3 ≠ 0)
    (hp : 0 < p) (hq : 0 < q) (e : ℕ → ℕ) (growth : ∀ k, ∃ L, ∀ n ≥ L, k ≤ e n) :
    Achievable ({0,d,3*d} : Finset ℕ) p q e ↔ 3*p < q := by
  have h2 : 0 < 2*d := by omega
  have he : ({0,d,3*d} : Finset ℕ) = shape d (2*d) := by
    unfold shape
    rw [show d+2*d=3*d by omega]
  rw [he,third_iff hd h2 (.inl res) hp hq e growth]
  have ha : Admissible (shape d (2*d)) := by
    intro l hl
    have hle := hl.two_le
    by_cases big : 3 < l
    · exact large_prime (by rw [shape_card hd h2]; exact big)
    have cases : l = 2 ∨ l = 3 := by omega
    rcases cases with rfl|rfl
    · refine ⟨1,by decide,?_⟩
      intro x hx
      simp only [shape,mem_insert,mem_singleton] at hx
      omega
    refine ⟨3-d%3,by omega,?_⟩
    intro x hx
    simp only [shape,mem_insert,mem_singleton] at hx
    omega
  exact and_iff_right ha

end PrimePatterns.Triples
