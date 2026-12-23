module
public import Center709
@[expose] public section
namespace Erdos709
open Finset
variable {D U : Finset ℕ} {s k M C H : ℕ}

theorem off_fourth (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) :
    (offSet D U).card^2 ≤ norm2 (U ×ˢ U) diff * (4*collisions D (12*k)) := by
  let f (p : Row) := 2 * diff p
  have eq : norm2 (U ×ˢ U) f = norm2 (U ×ˢ U) diff := by
    simp [norm2,rel,f]
  have h := cross_sq (U ×ˢ U) (live D (12*k)) f val
  rw [eq] at h
  refine le_trans (Nat.pow_le_pow_left ?_ 2) (h.trans (Nat.mul_le_mul_left _ (live_norm _ _)))
  unfold rel
  apply card_le_card_of_injOn (fun p => ((p.1,p.2.1),(p.2.2,f (p.1,p.2.1)/(p.2.2:ℤ))))
  · rintro ⟨x,y,d⟩ hp
    obtain ⟨a,ne,m⟩ := mem_filter.mp hp
    obtain ⟨hx,b⟩ := mem_product.mp a
    obtain ⟨hy,hd⟩ := mem_product.mp b
    have l := mem_Icc.mp (win hx)
    have r := mem_Icc.mp (win hy)
    change x ≠ y at ne
    change s+1 ≤ y ∧ y ≤ s+3*k*M at r
    change s+1 ≤ x ∧ x ≤ s+3*k*M at l
    obtain ⟨bd,_⟩ := band d hd
    have dv : (d:ℤ) ∣ f (x,y) := by
      have hh := Nat.modEq_iff_dvd.mp m.symm
      convert hh using 1
      simp [f,diff]; ring
    let q := f (x,y)/(d:ℤ)
    have e : (d:ℤ)*q = f (x,y) := Int.mul_ediv_cancel' dv
    have v : 2*(3*k*M) ≤ d*(12*k) := by
      calc
        _ ≤ 2*(3*k*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bd.le)
        _ = _ := by ring
    have pd : (0:ℤ) < d := by omega
    have lo : -((12*k:ℕ):ℤ) ≤ q := by
      apply le_of_mul_le_mul_left _ pd
      rw [e,mul_neg,← Nat.cast_mul]
      unfold f diff
      dsimp only
      omega
    have hi : q ≤ ((12*k:ℕ):ℤ) := by
      apply le_of_mul_le_mul_left _ pd
      rw [e,← Nat.cast_mul]
      simp only [f,diff]
      omega
    have nz : q ≠ 0 := by
      intro hq
      rw [hq,mul_zero] at e
      simp only [f,diff] at e
      omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr
      ⟨mem_product.mpr ⟨hd,mem_Icc.mpr ⟨lo,hi⟩⟩,nz⟩⟩,e.symm⟩
  · rintro ⟨x,y,d⟩ _ ⟨a,b,c⟩ _ e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1.1,e.1.2,e.2.1⟩

theorem aggregate (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) (small : U.card ≤ D.card)
    (hk : 0 < k) (hc : 0 < C) (scale : k ≤ 4*C*H)
    (size : D.card ≤ k^3) (cost : collisions D (12*k) ≤ C*D.card*k)
    (pop : ∀ x ∈ U, H ≤ deg D k s x) :
    energy D U ≤ 6401*C^3*D.card^2 := by
  let n := D.card
  have upper := (lift_fourth pop).trans ((center D k s).trans (cloud_fourth hk hc size cost))
  have h : (offSet D U).card ≤ 6400*C^3*n^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < H^4 by have : 0 < H := Nat.pos_of_mul_pos_left (hk.trans_le scale); positivity)
    calc
      _ ≤ (norm2 (U ×ˢ U) diff * (4*collisions D (12*k))) * H^4 :=
        Nat.mul_le_mul_right _ (off_fourth band win)
      _ = (norm2 (U ×ˢ U) diff * H^4) * (4*collisions D (12*k)) := by ring
      _ ≤ (40000*C*n^3*k^3)*(4*(C*n*k)) := Nat.mul_le_mul upper (Nat.mul_le_mul_left _ cost)
      _ = 160000*C^2*n^4*k^4 := by ring
      _ ≤ 160000*C^2*n^4*(4*C*H)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
      _ = _ := by ring
  rw [split_energy]
  have l : U.card*D.card ≤ C^3*n^2 := by
    rw [sq n]
    exact (Nat.mul_le_mul_right _ small).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact (Nat.add_le_add l h).trans (by unfold n; exact le_of_eq (by ring))
#print axioms aggregate
end Erdos709
