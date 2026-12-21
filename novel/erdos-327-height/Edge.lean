import Std

namespace Height327

def height (x y : Nat) := max (x / x.gcd y) (y / x.gcd y)

theorem scale {k g u v : Nat} (hg : 0 < g) (h : u.Coprime v) :
    g*u + g*v ∣ k*(g*u)*(g*v) ↔ u+v ∣ k*g := by
  have hu : (u+v).Coprime u := by
    unfold Nat.Coprime
    rw [Nat.add_comm, Nat.gcd_add_self_left]
    exact h.symm
  have hv : (u+v).Coprime v := by
    unfold Nat.Coprime
    rw [Nat.gcd_add_self_left]
    exact h
  rw [← Nat.left_distrib, show k*(g*u)*(g*v) = g*(k*g*(u*v)) by ac_rfl]
  constructor
  · intro he
    exact (hu.mul_right hv).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg he)
  · rintro ⟨t,ht⟩
    exact ⟨t*(u*v), by rw [ht]; ac_rfl⟩

theorem coordinates {x y k : Nat} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (he : x+y ∣ k*x*y) :
    ∃ u v t : Nat, 0 < u ∧ 0 < v ∧ 0 < t ∧ u.Coprime v ∧ height x y = max u v ∧
      k*x = t*u*(u+v) ∧ k*y = t*v*(u+v) := by
  let g := x.gcd y
  let u := x/g
  let v := y/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hu : g*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hv : g*v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have h := (scale (k := k) hg hc).mp (by rw [hu,hv]; exact he)
  obtain ⟨t,ht⟩ := h
  refine ⟨u,v,t,Nat.pos_of_mul_pos_left (hu.symm ▸ hx : 0 < g*u),
    Nat.pos_of_mul_pos_left (hv.symm ▸ hy : 0 < g*v),?_,hc,rfl,?_,?_⟩
  · exact Nat.pos_of_mul_pos_left (ht ▸ Nat.mul_pos hk hg : 0 < (u+v)*t)
  · calc
      k*x = k*g*u := by rw [Nat.mul_assoc,hu]
      _ = _ := by rw [ht]; ac_rfl
  · calc
      k*y = k*g*v := by rw [Nat.mul_assoc,hv]
      _ = _ := by rw [ht]; ac_rfl

end Height327
