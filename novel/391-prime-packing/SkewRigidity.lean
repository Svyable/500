import SkewInverse

namespace PrimePatterns.Selection.Skew
open Finset

/-- At any tolerance, every successful finite witness contains a translate
of the canonical minimal witness. No admissibility hypothesis is needed. -/
theorem forced {d p q : ℕ} {W : Finset ℕ} (hd : 0 < d)
    (cost : Costs (skew d) W p q) :
    Contains W (hook d (5*needed p q+2)) := by
  cases hk : needed p q with
  | zero =>
    have hit : Contains W (skew d) := by
      by_contra hno
      have := cost W (Subset.refl _) hno
      simp at this
    obtain ⟨z,hz⟩ := hit
    refine ⟨z,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact hz (3*d) (by simp [skew])
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> apply hz <;> simp [skew]
  | succ k =>
    rw [show 5*k.succ+2 = 5*k+7 by omega]
    by_contra hn
    obtain ⟨D,hD,avoid,cheap⟩ := without_hook hd W hn
    have h := cost _ sdiff_subset avoid
    rw [Finset.sdiff_sdiff_eq_self hD] at h
    have h1 := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 5*k+3)
    rw [← Nat.mul_assoc,Nat.mul_left_comm _ q] at h1
    have h2 := h1.trans_le (Nat.mul_le_mul_left q cheap)
    rw [Nat.mul_left_comm q,← Nat.mul_assoc (2*k+1)] at h2
    exact h2.not_ge (Nat.mul_le_mul_right _ (prev hk))

theorem hook_suffices {d p q : ℕ} (hd : 0 < d) (lt : 5*p < 2*q) :
    Costs (skew d) (hook d (5*needed p q+2)) p q := by
  intro B _ hn
  rw [hook_card hd,Nat.mul_comm p]
  have h := target lt
  rw [Nat.mul_comm _ q] at h
  exact h.trans_le (Nat.mul_le_mul_left _ (hook_cost hd _ hn))

theorem finite_iff_hook {d p q : ℕ} (hd : 0 < d) (lt : 5*p < 2*q) (W : Finset ℕ) :
    (∃ A ⊆ W, Costs (skew d) A p q) ↔ Contains W (hook d (5*needed p q+2)) := by
  constructor
  · rintro ⟨A,sub,cost⟩
    obtain ⟨z,hz⟩ := forced hd cost
    exact ⟨z,fun a ha => sub (hz a ha)⟩
  rintro ⟨z,hz⟩
  let f := fun x => z+x
  have inj : Function.Injective f := fun _ _ he => Nat.add_left_cancel he
  refine ⟨_,?_,carry (hook_suffices hd lt) f inj.injOn ?_⟩
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hz i hi
  rintro B ⟨u,hu⟩
  exact ⟨z+u,fun a ha => mem_image.mpr ⟨u+a,hu a ha,(Nat.add_assoc _ _ _).symm⟩⟩

theorem smallest {d p q : ℕ} {W : Finset ℕ} (hd : 0 < d)
    (cost : Costs (skew d) W p q) :
    5*needed p q+3 ≤ W.card ∧ (W.card = 5*needed p q+3 →
      ∃ z : ℕ, W = (hook d (5*needed p q+2)).image (z + ·)) := by
  obtain ⟨z,hz⟩ := forced hd cost
  let H := hook d (5*needed p q+2)
  have sub : H.image (z + ·) ⊆ W := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact hz i hi
  have eq : (H.image (z + ·)).card = 5*needed p q+3 := by
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
    exact hook_card hd _
  exact ⟨eq.symm.le.trans (card_le_card sub),fun h =>
    ⟨z,(eq_of_subset_of_card_le sub (h.trans eq.symm).le).symm⟩⟩

end PrimePatterns.Selection.Skew
