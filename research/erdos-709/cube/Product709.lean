module
public import Cube709

/-! A criterion in terms of distinct short multiples and the energy on the
union. The two factors are measured on the same subset and in the same window. -/
@[expose] public section
namespace Erdos709
open Finset
variable {A D : Finset ℕ} {M k s : ℕ}

def products (D : Finset ℕ) (k : ℕ) :=
  (D ×ˢ Icc 1 k).image stepSize

private theorem reps (D : Finset ℕ) (k : ℕ) :
    ∃ P ⊆ D ×ˢ Icc 1 k, P.card = (products D k).card ∧ ∀ z, loadAt P z ≤ 1 := by
  classical
  have h (z : ℕ) : ∃ p : ℕ × ℕ, z ∈ products D k →
      p ∈ D ×ˢ Icc 1 k ∧ stepSize p = z := by
    by_cases hz : z ∈ products D k
    · obtain ⟨p,hp,e⟩ := mem_image.mp hz
      exact ⟨p,fun _ => ⟨hp,e⟩⟩
    · exact ⟨(0,0),fun h => False.elim (hz h)⟩
  choose g hg using h
  refine ⟨(products D k).image g,?_,card_image_of_injOn ?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (hg z hz).1
  · intro x hx y hy e
    exact (hg x hx).2.symm.trans ((congrArg stepSize e).trans (hg y hy).2)
  · intro z
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp c
    exact congrArg g ((hg x hx).2.symm.trans ((b.trans d.symm).trans (hg y hy).2))

theorem product_energy (hd : ∀ d ∈ D, 0 < d ∧ d ≤ M) (hk : 0 < k) (s : ℕ) :
    let U := neighborhood D s (3*k*M)
    (products D k).card^2 * k ≤ U.card * energy D U := by
  obtain ⟨P,hp,he,hc⟩ := reps D k
  simpa only [he,mul_one] using shift_energy hd hk hp hc s

/-- An actual failed matching forces strict inequality in the reverse
direction from the sufficient product-energy test. -/
theorem obstruction (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (fail : ¬ HasDistinctMultiples A s (3*k*M)) :
    ∃ D ⊆ A, let U := neighborhood D s (3*k*M)
      U.card < D.card ∧ (products D k).card^2*k < D.card * energy D U := by
  by_contra bad
  apply fail
  apply matching_of_energy hd hk
  intro D sub U small
  obtain ⟨P,hp,he,hc⟩ := reps D k
  obtain ⟨d,a⟩ := card_pos.mp (show 0 < D.card by omega)
  have pos : 0 < (products D k).card := card_pos.mpr
    ⟨_,mem_image_of_mem stepSize (show (d,1) ∈ D ×ˢ Icc 1 k from mem_product.mpr ⟨a,mem_Icc.mpr ⟨le_rfl,hk⟩⟩)⟩
  refine ⟨P,1,card_pos.mp (he.symm ▸ pos),hp,hc,?_⟩
  rw [mul_one,he]
  exact le_of_not_gt fun e => bad ⟨D,sub,small,e⟩

/-- Finite constants for a two-sided average condition. No pointwise cap
on the number of divisors of an individual displacement is assumed. -/
theorem average_cube {C R : ℕ}
    (hd : ∀ d ∈ A, 0 < d ∧ d ≤ M) (hk : 0 < k)
    (size : C^2*R*A.card ≤ k^3)
    (bounds : ∀ D ⊆ A, let U := neighborhood D s (3*k*M)
      U.card < D.card →
      D.card*k ≤ C*(products D k).card ∧ energy D U ≤ R*D.card^2) :
    HasDistinctMultiples A s (3*k*M) := by
  by_contra fail
  obtain ⟨D,sub,small,lt⟩ := obstruction hd hk fail
  obtain ⟨p,e⟩ := bounds D sub small
  have hc : 0 < C := by
    have pos := Nat.mul_pos (show 0 < D.card by omega) hk
    exact Nat.pos_of_mul_pos_right (pos.trans_le p)
  have bad := Nat.mul_lt_mul_of_pos_left lt (pow_pos hc 2)
  apply (not_le_of_gt bad)
  calc
    _ ≤ C^2 * (D.card * (R * D.card^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)
    _ = D.card^2 * (C^2*R*D.card) := by ring
    _ ≤ D.card^2 * k^3 := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (card_le_card sub)).trans size)
    _ = (D.card*k)^2 * k := by ring
    _ ≤ (C*(products D k).card)^2 * k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left p 2)
    _ = _ := by ring
#print axioms product_energy
#print axioms obstruction
#print axioms average_cube
end Erdos709
