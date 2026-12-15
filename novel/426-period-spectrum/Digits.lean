import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic

namespace Atlas426.Newman

/-- The first differing base-`p` digit of two integers is at position `j`
when their difference has this exact divisibility. -/
def Level (p : ℕ) (j : ℕ) (z : ℤ) : Prop :=
  (p : ℤ) ^ j ∣ z ∧ ¬ (p : ℤ) ^ (j + 1) ∣ z

private theorem lower_digit {p j n : ℕ} {z : ℤ} (h : Level p j z) (hj : j < n)
    (w : ℤ) : Level p j (z + (p : ℤ) ^ n * w) := by
  have hi : (p : ℤ) ^ (j + 1) ∣ (p : ℤ) ^ n * w :=
    dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hj)) _
  exact ⟨Int.dvd_add h.1 (Int.dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ j)) hi),
    fun hd => h.2 ((Int.dvd_add_left hi).mp hd)⟩

private theorem top_digit {p a b : ℕ} (hp : p.Prime) (ha : a < p) (hb : b < p)
    (hne : a ≠ b) (n : ℕ) : Level p n ((p : ℤ) ^ n * (a - (b : ℤ))) := by
  refine ⟨Int.dvd_mul_right _ _, ?_⟩
  have hp0 : (p : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hp.ne_zero
  rw [Int.pow_succ, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero hp0)]
  intro hd
  have he : (a : ℤ) % p = (b : ℤ) % p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr ha),
      Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hb)] at he
  exact hne (Int.ofNat_inj.mp he)

/-- Free choice at the designated digit positions gives exactly `p ^ S.card` points.
Distinct choices differ at a position in `S`, even in the presence of borrows. -/
theorem standard_tile {p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    ∃ B : Finset ℤ, B.card = p ^ S.card ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ j ∈ S, Level p j (x - y)) ∧
      0 ∈ B ∧ ∀ j ∈ S, (p : ℤ) ^ j ∈ B := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨{0}, by simp, by simp⟩
  | insert n S hn ih =>
    obtain ⟨B, hB, diff, h0, hbasis⟩ := ih
    let P := B ×ˢ Finset.range p
    let f : ℤ × ℕ → ℤ := fun u => u.1 + (p : ℤ) ^ n * u.2
    have sep : ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        ∃ j ∈ insert n S, Level p j (f u - f v) := by
      rintro ⟨x, a⟩ hu ⟨y, b⟩ hv hne
      obtain ⟨hx, ha⟩ := Finset.mem_product.mp hu
      obtain ⟨hy, hb⟩ := Finset.mem_product.mp hv
      change ∃ j ∈ insert n S, Level p j
        (x + (p : ℤ) ^ n * a - (y + (p : ℤ) ^ n * b))
      rw [add_sub_add_comm, ← Int.mul_sub]
      by_cases hxy : x = y
      · subst y
        rw [sub_self, zero_add]
        exact ⟨n, Finset.mem_insert_self _ _, top_digit hp (Finset.mem_range.mp ha)
          (Finset.mem_range.mp hb) (fun he => hne (Prod.ext rfl he)) n⟩
      · obtain ⟨j, hj, h⟩ := diff x hx y hy hxy
        exact ⟨j, Finset.mem_insert_of_mem hj, lower_digit h (hn j hj) _⟩
    have inj : Set.InjOn f (↑P : Set (ℤ × ℕ)) := by
      intro u hu v hv he
      by_contra hne
      obtain ⟨_, _, h⟩ := sep u hu v hv hne
      exact h.2 (by rw [he, sub_self]; exact dvd_zero _)
    have keep (x : ℤ) (hx : x ∈ B) : x ∈ P.image f := by
      exact Finset.mem_image.mpr ⟨(x, 0), Finset.mk_mem_product hx (Finset.mem_range.mpr hp.pos),
        by simp [f]⟩
    refine ⟨P.image f, ?_, ?_, keep 0 h0, ?_⟩
    · have hnot : n ∉ S := fun h => (Nat.lt_irrefl n) (hn n h)
      rw [Finset.card_image_of_injOn inj, Finset.card_insert_of_notMem hnot, pow_succ]
      simp only [P, Finset.card_product, hB, Finset.card_range]
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact sep u hu v hv (fun he => hxy (congrArg f he))
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_image.mpr ⟨(0, 1),
          Finset.mk_mem_product h0 (Finset.mem_range.mpr hp.one_lt), by simp [f]⟩
      · exact keep _ (hbasis j hj)

/-- The cardinality and permitted difference levels of the digit construction. -/
theorem digit_set {p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    ∃ B : Finset ℤ, B.card = p ^ S.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ j ∈ S, Level p j (x - y) := by
  obtain ⟨B, hB, diff, _⟩ := standard_tile hp S
  exact ⟨B, hB, diff⟩

end Atlas426.Newman

#print axioms Atlas426.Newman.standard_tile

#print axioms Atlas426.Newman.digit_set
