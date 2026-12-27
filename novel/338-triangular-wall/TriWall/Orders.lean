import TriWall.Basic

/-!
# The two orders of the triangular numbers: what is unconditional

* `not_hasOrder_two`: infinitely many integers (all `m ≡ 5 mod 9`) are not sums of two
  triangular numbers, so neither order is at most `2`.
* `orderInf_eq_three_iff`: for a monotone order predicate that fails at `2`, FC's infimum
  equals `3` exactly when the predicate holds at `3`.
* `basisOrder_tri_eq_three`: Gauss's three-triangular theorem gives `basisOrder Tri = 3`.
* `restrictedOrder_tri_eq_three_iff`: `restrictedOrder Tri = 3` holds exactly when
  `HasRestrictedOrder Tri 3` does.
-/

open Filter

namespace Erdos338

lemma HasOrder.mono {A : Set ℕ} {h h' : ℕ} (hA : HasOrder A h) (hh : h ≤ h') : HasOrder A h' :=
  Filter.Eventually.mono hA fun _ ⟨S, hS, hc, hs⟩ => ⟨S, hS, hc.trans hh, hs⟩

lemma HasRestrictedOrder.mono {A : Set ℕ} {t t' : ℕ} (hA : HasRestrictedOrder A t)
    (ht : t ≤ t') : HasRestrictedOrder A t' :=
  Filter.Eventually.mono hA fun _ ⟨S, hS, hc, hs⟩ => ⟨S, hS, hc.trans ht, hs⟩

/-- A restricted representation is in particular an unrestricted one. -/
lemma HasRestrictedOrder.hasOrder {A : Set ℕ} {t : ℕ} (hA : HasRestrictedOrder A t) :
    HasOrder A t :=
  Filter.Eventually.mono hA fun m ⟨S, hS, hc, hs⟩ => ⟨S.val, fun x hx => hS x hx, hc, by
    rw [← hs]; exact (Finset.sum_val S)⟩

/-- A multiset of at most two triangular numbers sums to `tri a + tri b` for some `a, b`
(missing terms are `tri 0 = 0`). -/
lemma sum_le_two {S : Multiset ℕ} (hS : ∀ x ∈ S, x ∈ Tri) (hc : S.card ≤ 2) :
    ∃ a b, S.sum = tri a + tri b := by
  rcases Nat.lt_or_ge S.card 2 with h | h
  · rcases Nat.lt_or_ge S.card 1 with h' | h'
    · have : S = 0 := Multiset.card_eq_zero.1 (by omega : S.card = 0)
      exact ⟨0, 0, by simp [this, tri]⟩
    · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (by omega : S.card = 1)
      obtain ⟨a, rfl⟩ := hS x (by simp)
      exact ⟨a, 0, by simp [tri]⟩
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 (by omega : S.card = 2)
    obtain ⟨a, rfl⟩ := hS x (by simp)
    obtain ⟨b, rfl⟩ := hS y (by simp)
    exact ⟨a, b, by simp [tri]⟩

/-- **No two-term representation.** The triangular numbers are not a basis of order `2`:
every `m ≡ 5 (mod 9)` fails, because triangular numbers are `0, 1, 3, 6 (mod 9)`. -/
theorem not_hasOrder_two : ¬ HasOrder Tri 2 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨S, hS, hc, hs⟩ := hN (9 * N + 5) (by omega)
  obtain ⟨a, b, hab⟩ := sum_le_two hS hc
  have := tri_add_tri_mod_nine a b
  omega

theorem not_hasOrder_of_le_two {h : ℕ} (hh : h ≤ 2) : ¬ HasOrder Tri h :=
  fun H => not_hasOrder_two (H.mono hh)

theorem not_hasRestrictedOrder_of_le_two {t : ℕ} (ht : t ≤ 2) : ¬ HasRestrictedOrder Tri t :=
  fun H => not_hasOrder_of_le_two ht H.hasOrder

/-- FC's infimum over a monotone order predicate that fails at every `k ≤ 2` equals `3`
exactly when the predicate holds at `3`. -/
lemma orderInf_eq_three_iff {P : ℕ → Prop} (mono : ∀ {a b}, P a → a ≤ b → P b)
    (low : ∀ {a}, a ≤ 2 → ¬ P a) : (⨅ (t : ℕ) (_ : P t), (t : ℕ∞)) = 3 ↔ P 3 := by
  constructor
  · intro h
    have hlt : (⨅ (t : ℕ) (_ : P t), (t : ℕ∞)) < 4 := by rw [h]; decide
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hPt, ht4⟩ := iInf_lt_iff.1 ht
    have : t < 4 := by exact_mod_cast ht4
    exact mono hPt (by omega)
  · intro h3
    refine le_antisymm (iInf₂_le 3 h3) (le_iInf₂ fun t ht => ?_)
    by_contra hlt
    have : t < 3 := by exact_mod_cast (not_le.1 hlt)
    exact low (by omega) ht

lemma three_le_orderInf {P : ℕ → Prop} (low : ∀ {a}, a ≤ 2 → ¬ P a) :
    (3 : ℕ∞) ≤ ⨅ (t : ℕ) (_ : P t), (t : ℕ∞) := by
  refine le_iInf₂ fun t ht => ?_
  by_contra hlt
  have : t < 3 := by exact_mod_cast (not_le.1 hlt)
  exact low (by omega) ht

/-- Unconditional lower bound: `3 ≤ basisOrder Tri`. -/
theorem three_le_basisOrder : (3 : ℕ∞) ≤ basisOrder Tri :=
  three_le_orderInf not_hasOrder_of_le_two

/-- Unconditional lower bound: `3 ≤ restrictedOrder Tri`. -/
theorem three_le_restrictedOrder : (3 : ℕ∞) ≤ restrictedOrder Tri :=
  three_le_orderInf not_hasRestrictedOrder_of_le_two

theorem basisOrder_tri_eq_three_iff : basisOrder Tri = 3 ↔ HasOrder Tri 3 :=
  orderInf_eq_three_iff (fun h hab => h.mono hab) not_hasOrder_of_le_two

theorem restrictedOrder_tri_eq_three_iff_hasRestrictedOrder :
    restrictedOrder Tri = 3 ↔ HasRestrictedOrder Tri 3 :=
  orderInf_eq_three_iff (fun h hab => h.mono hab) not_hasRestrictedOrder_of_le_two

/-- Gauss's Eureka theorem (1796), in the exact form of `Nat.sum_three_triangular` in
dumdave-tech/lean-three-squares: every natural number is a sum of three triangular numbers. -/
def GaussEureka : Prop :=
  ∀ n : ℕ, ∃ a b c : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 = n

/-- **Basis order three.** Gauss's three-triangular theorem gives `basisOrder Tri = 3`;
the lower bound is `not_hasOrder_two`. -/
theorem basisOrder_tri_eq_three (hG : GaussEureka) : basisOrder Tri = 3 := by
  rw [basisOrder_tri_eq_three_iff]
  refine Eventually.of_forall fun m => ?_
  obtain ⟨a, b, c, h⟩ := hG m
  exact ⟨{tri a, tri b, tri c}, by simp [tri_mem], by simp, by simp only [tri] at h ⊢; simp; omega⟩

end Erdos338
