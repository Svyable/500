import TriWall.Orders

/-!
# The exact wall for the restricted order

Distinct triangular numbers `tri a < tri b < tri c` correspond to distinct odd squares
`(2a+1)² < (2b+1)² < (2c+1)²` with `8 (tri a + tri b + tri c) + 3` their sum. Every
residue `3 (mod 8)` sum of three squares uses odd squares only. So "every large `m` is a
sum of at most three distinct triangular numbers" is, exactly, the statement that only
finitely many `n ≡ 3 (mod 8)` are neither a sum of three distinct squares nor of the
form `s² + 2` (the single-term case `m = tri a`, where `8m + 3 = (2a+1)² + 1² + 1²`).
-/

open Filter

namespace Erdos338

/-- `n` is a sum of three distinct squares. -/
def ThreeDistinctSquares (n : ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n

/-- The wall: `n ≡ 3 (mod 8)` that are neither a sum of three distinct squares nor a
square plus `2`. -/
def wallSet : Set ℕ :=
  {n | n % 8 = 3 ∧ ¬ ThreeDistinctSquares n ∧ ¬ ∃ s : ℕ, s ^ 2 + 2 = n}

/-- From the square side to a restricted triangular representation. -/
lemma rep_of_good {m : ℕ} (h : ThreeDistinctSquares (8 * m + 3) ∨ ∃ s, s ^ 2 + 2 = 8 * m + 3) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ Tri) ∧ S.card ≤ 3 ∧ ∑ x ∈ S, x = m := by
  rcases h with ⟨x, y, z, hxy, hyz, hs⟩ | ⟨s, hs⟩
  · have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 3 := by omega
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_three_sq_mod_eight hmod
    have ex := odd_sq_eq x hx
    have ey := odd_sq_eq y hy
    have ez := odd_sq_eq z hz
    have hab : tri (x / 2) < tri (y / 2) := tri_strictMono (by omega)
    have hbc : tri (y / 2) < tri (z / 2) := tri_strictMono (by omega)
    refine ⟨{tri (x / 2), tri (y / 2), tri (z / 2)}, by simp [tri_mem], Finset.card_le_three, ?_⟩
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega
  · have hs8 : s ^ 2 % 8 = 1 := by omega
    have hodd : s % 2 = 1 := by rcases sq_mod_eight s with h | h <;> omega
    have es := odd_sq_eq s hodd
    exact ⟨{tri (s / 2)}, by simp [tri_mem], by simp, by simp; omega⟩

/-- From a restricted triangular representation to the square side. -/
lemma good_of_rep {m : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ∈ Tri) (hc : S.card ≤ 3)
    (hs : ∑ x ∈ S, x = m) :
    ThreeDistinctSquares (8 * m + 3) ∨ ∃ s, s ^ 2 + 2 = 8 * m + 3 := by
  -- the single-term case
  have single : ∀ a, m = tri a → ∃ s, s ^ 2 + 2 = 8 * m + 3 := fun a ha =>
    ⟨2 * a + 1, by rw [← eight_tri_add_one, ha]⟩
  interval_cases hk : S.card
  · rw [Finset.card_eq_zero.1 hk] at hs
    exact Or.inr (single 0 (by simp at hs; simp [← hs, tri]))
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hk
    obtain ⟨a, rfl⟩ := mem_Tri.1 (hS x (by simp))
    exact Or.inr (single a (by simpa using hs.symm))
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hk
    obtain ⟨a, rfl⟩ := mem_Tri.1 (hS x (by simp))
    obtain ⟨b, rfl⟩ := mem_Tri.1 (hS y (by simp))
    rw [Finset.sum_pair hxy] at hs
    have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    by_cases ha : a = 0
    · subst ha; exact Or.inr (single b (by simp [tri] at hs ⊢; omega))
    by_cases hb : b = 0
    · subst hb; exact Or.inr (single a (by simp [tri] at hs ⊢; omega))
    left
    obtain ⟨u, v, w, h1, h2, h3⟩ :=
      sort_three (p := 1) (q := 2 * a + 1) (r := 2 * b + 1) (by omega) (by omega) (by omega)
    refine ⟨u, v, w, h1, h2, ?_⟩
    rw [h3, ← eight_tri_add_one, ← eight_tri_add_one]
    omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hk
    obtain ⟨a, rfl⟩ := mem_Tri.1 (hS x (by simp))
    obtain ⟨b, rfl⟩ := mem_Tri.1 (hS y (by simp))
    obtain ⟨c, rfl⟩ := mem_Tri.1 (hS z (by simp))
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at hs
    left
    obtain ⟨u, v, w, h1, h2, h3⟩ :=
      sort_three (p := 2 * a + 1) (q := 2 * b + 1) (r := 2 * c + 1)
        (fun h => hxy (by rw [show a = b by omega])) (fun h => hyz (by rw [show b = c by omega]))
        (fun h => hxz (by rw [show a = c by omega]))
    refine ⟨u, v, w, h1, h2, ?_⟩
    rw [h3, ← eight_tri_add_one, ← eight_tri_add_one, ← eight_tri_add_one]
    omega

/-- **Exact wall.** Every large integer is a sum of at most three distinct triangular
numbers if and only if the wall set is finite. -/
theorem hasRestrictedOrder_three_iff : HasRestrictedOrder Tri 3 ↔ wallSet.Finite := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine (Set.finite_Iio (8 * N + 3)).subset fun n ⟨h8, hT, hsq⟩ => ?_
    by_contra hn
    simp only [Set.mem_Iio, not_lt] at hn
    have hn' : n = 8 * (n / 8) + 3 := by omega
    obtain ⟨S, hS, hc, hs⟩ := hN (n / 8) (by omega)
    rcases good_of_rep hS hc hs with h | h
    · exact hT (hn' ▸ h)
    · exact hsq (hn' ▸ h)
  · intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    refine eventually_atTop.2 ⟨B, fun m hm => rep_of_good ?_⟩
    by_contra hbad
    push Not at hbad
    have : 8 * m + 3 ∈ wallSet := ⟨by omega, hbad.1, fun ⟨s, hs⟩ => hbad.2 s hs⟩
    have := hB this
    omega

/-- **Restricted order three, exactly.** `restrictedOrder Tri = 3` if and only if only
finitely many `n ≡ 3 (mod 8)` are neither a sum of three distinct squares nor a square
plus `2`. No hypothesis: the lower bound is `not_hasOrder_two`. -/
theorem restrictedOrder_tri_eq_three_iff : restrictedOrder Tri = 3 ↔ wallSet.Finite :=
  restrictedOrder_tri_eq_three_iff_hasRestrictedOrder.trans hasRestrictedOrder_three_iff

end Erdos338
