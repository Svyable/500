module
public import Collision709
@[expose] public section
namespace Erdos709
open Finset
variable {D A : Finset ℕ} {k M s C : ℕ}

/-- Product Cauchy using a longer multiplier interval for the collisions. -/
theorem short_products (D : Finset ℕ) (k : ℕ) :
    (D.card*k)^2 ≤ (products D k).card * collisions D (12*k) := by
  have h := Vertical.card_sq_le_image_mul_fiberPairs (D ×ˢ Icc 1 k) stepSize
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro p hp
  simp only [equalProducts,mem_filter,mem_product,mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1,hp.1.1.2.1,by omega⟩,⟨hp.1.2.1,hp.1.2.2.1,by omega⟩⟩,hp.2⟩

private theorem numerical {n u a w e : ℕ}
    (hk : 0 < k) (hc : 0 < C) (sm : u < n)
    (prod : (n*k)^2 ≤ w*(C*n*k))
    (off : a^2 ≤ 2*u^3*(C*n*k))
    (split : e = u*n + a)
    (bad : w^2*k < n*e) : k^5 < 6*C^5*n^2 := by
  have hn : 0 < n := by omega
  have low : n*k ≤ w*C := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn hk)
    calc
      _ = (n*k)^2 := by ring
      _ ≤ _ := prod
      _ = _ := by ring
  have upper : e^2 ≤ 6*C*k*n^4 := by
    have am (x y : ℕ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by
      rcases le_total x y with h | h
      · nlinarith [Nat.mul_le_mul_left (y-x) h,Nat.sub_add_cancel h]
      · nlinarith [Nat.mul_le_mul_left (x-y) h,Nat.sub_add_cancel h]
    rw [split]
    calc
      _ ≤ _ := am (u*n) a
      _ ≤ 2*(n*n)^2 + 2*(2*n^3*(C*n*k)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ sm.le) _))
          (Nat.mul_le_mul_left _ (off.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sm.le _)))))
      _ ≤ 2*(n*n)^2*(C*k) + 2*(2*n^3*(C*n*k)) :=
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.mul_pos hc hk)) _)
      _ = _ := by ring
  have small : (n*k)^2*k < n*e*C^2 := by
    calc
      _ ≤ (w*C)^2*k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 2)
      _ = w^2*k*C^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right bad (pow_pos hc 2)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    k^5*(n^4*k) = ((n*k)^2*k)^2 := by ring
    _ < (n*e*C^2)^2 := Nat.pow_lt_pow_left small (by decide)
    _ = e^2*(n^2*C^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ upper
    _ = 6*C^5*n^2*(n^4*k) := by ring

theorem band_matching (hk : 0 < k) (hc : 0 < C)
    (band : ∀ d ∈ A, M < 2*d ∧ d ≤ M)
    (size : 6*C^5*A.card^2 ≤ k^5)
    (bound : ∀ D ⊆ A, collisions D (12*k) ≤ C*D.card*k) (s : ℕ) :
    HasDistinctMultiples A s (3*k*M) := by
  by_contra fail
  have hd (d) (h : d ∈ A) : 0 < d ∧ d ≤ M := by have := band d h; omega
  obtain ⟨D,sub,small,lt⟩ := obstruction hd hk fail
  let U := neighborhood D s (3*k*M)
  have win : U ⊆ window s (3*k*M) := fun _ h => (mem_filter.mp h).1
  have off := off_sq (fun d h => band d (sub h)) win
  have upper := numerical hk hc small
    ((short_products D k).trans (Nat.mul_le_mul_left _ (bound D sub)))
    (off.trans (Nat.mul_le_mul_left _ (bound D sub))) (split_energy D U) lt
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_le_card sub) 2)).trans size)) upper
end Erdos709
