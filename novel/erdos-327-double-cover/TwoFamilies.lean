import Mathlib

/-! A finite estimate from two disjoint families of pairs. -/
namespace TwoFamilies
open Finset

def miss (A : Finset ℕ) (R : ℕ → Bool) (m : ℕ) :=
  ((Icc 1 m) \ A).filter (fun x => R x)

theorem count {A : Finset ℕ} {R : ℕ → Bool} {l m i j : ℕ} (hl : l ≤ m)
    (f : ℕ → ℕ)
    (hf : ∀ k ∈ Ioc i j, l < f k ∧ f k ≤ m ∧ f k ∉ A ∧ R (f k))
    (hinj : Set.InjOn f (Ioc i j : Finset ℕ)) :
    (miss A R l).card + (j - i) ≤ (miss A R m).card := by
  have hs : miss A R l ⊆ miss A R m := by
    intro x hx
    simp only [miss, mem_filter, mem_sdiff, mem_Icc] at hx ⊢
    exact ⟨⟨⟨hx.1.1.1, hx.1.1.2.trans hl⟩, hx.1.2⟩, hx.2⟩
  have sub : (Ioc i j).image f ⊆ miss A R m \ miss A R l := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2,h3,h4⟩ := hf k hk
    simp only [miss, mem_filter, mem_sdiff, mem_Icc]
    exact ⟨⟨⟨⟨by omega,h2⟩,h3⟩,h4⟩,fun h => h1.not_ge h.1.1.2⟩
  have h := card_le_card sub
  rw [card_image_of_injOn hinj, Nat.card_Ioc, card_sdiff_of_subset hs] at h
  have := card_le_card hs
  omega

set_option maxHeartbeats 2000000 in
/-- A uniform upper estimate for both multipliers, valid also at N = 0. -/
theorem bound {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (h : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ x * y) :
    1000 * A.card ≤ 863 * N + 12000 := by
  let R (x : ℕ) := decide (3 ∣ x)
  let T (x : ℕ) := !R x
  have three (m : ℕ) : (miss A R (m / 4)).card + (m / 6 - m / 12) ≤
      (miss A R m).card := by
    refine count ?_ (fun k => if 3*k ∈ A then 6*k else 3*k) ?_ ?_
    · omega
    · intro k hk
      have := mem_Ioc.mp hk
      simp only [R, decide_eq_true_eq]
      split
      · rename_i hk'
        exact ⟨by omega,by omega,fun hb => h _ hk' _ hb (by omega) ⟨2*k,by ring⟩,by omega⟩
      · exact ⟨by omega,by omega,by assumption,by omega⟩
    · intro i hi j hj he
      have h1 := mem_Ioc.mp hi
      have h2 := mem_Ioc.mp hj
      dsimp only at he
      split_ifs at he <;> omega
  let t (k : ℕ) := k + (k-1)/2
  have five (m : ℕ) : (miss A T (m / 16)).card + (m / 30 - (m / 120 + 1)) ≤
      (miss A T m).card := by
    refine count ?_ (fun k => if 5*t k ∈ A then 20*t k else 5*t k) ?_ ?_
    · omega
    · intro k hk
      have := mem_Ioc.mp hk
      have ht : m < 80*t k ∧ 20*t k ≤ m ∧ ¬ 3 ∣ t k := by unfold t; omega
      simp only [T, R, Bool.not_eq_true', decide_eq_false_iff_not]
      split
      · rename_i hk'
        exact ⟨by omega,by omega,fun hb => h _ hk' _ hb (by omega) ⟨4*t k,by ring⟩,by omega⟩
      · exact ⟨by omega,by omega,by assumption,by omega⟩
    · intro i hi j hj he
      have h1 := mem_Ioc.mp hi
      have h2 := mem_Ioc.mp hj
      unfold t at he
      dsimp only at he
      split_ifs at he <;> omega
  have total : (miss A R N).card + (miss A T N).card = N - A.card := by
    have e := card_filter_add_card_filter_not (s := Icc 1 N \ A) (fun x => R x = true)
    simpa [miss, T, card_sdiff_of_subset hA] using e
  have hn : A.card ≤ N := by simpa using card_le_card hA
  have p (m : ℕ) : 12 * (miss A R (m/4)).card + m ≤ 12 * (miss A R m).card + 12 := by
    have := three m
    omega
  have q (m : ℕ) : 120 * (miss A T (m/16)).card + 3*m ≤ 120 * (miss A T m).card + 240 := by
    have := five m
    omega
  have h1 := p N
  have h2 := p (N/4)
  have h3 := p (N/4/4)
  have h4 := p (N/4/4/4)
  have h5 := p (N/4/4/4/4)
  have h6 := q N
  have h7 := q (N/16)
  have h8 := q (N/16/16)
  omega

#print axioms bound
end TwoFamilies
