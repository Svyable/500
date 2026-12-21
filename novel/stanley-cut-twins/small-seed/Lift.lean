/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace SmallCutTwins

variable {R : Type*} [CommRing R]

def extra (D : R →+ R) (c t x y : R) : R :=
  c * (x * D y + D x * y) + t * D x * D y

/-- Multiplication of two closed-or-open factors: the old product plus
    exactly one marked-edge factor times the correction. -/
theorem keep_or_cut (D : R →+ R) (c t x y : R) :
    (c*x + t * D x) * (c*y + t * D y) = c^2*x*y + t * extra D c t x y := by
  unfold extra
  ring

/-- A single four-copy round. Here `m` stands for the old cut grade `t^r`.
    A root-closing operator commutes with multiplication by `m`. -/
theorem lift_order (D : R →+ R) (c t z m u v : R)
    (scale : ∀ x, D (m * x) = m * D x) (h : m ∣ u - v) :
    (t * m ^ 2) ∣
      z * ((c*(z*u^2) + t * D (z*u^2)) * (c*(z*v^2) + t * D (z*v^2)) -
        (c*(z*u*v) + t * D (z*u*v)) ^ 2) := by
  obtain ⟨w, hw⟩ := h
  let p := z*u^2
  let s := z*v^2
  let q := z*u*v
  let k := z*u*w
  let l := -(z*v*w)
  let a := z*w^2
  have hK : p-q = m*k := by
    dsimp [p,q,k]
    calc
      z*u^2-z*u*v = z*u*(u-v) := by ring
      _ = _ := by rw [hw]; ring
  have hL : s-q = m*l := by
    dsimp [s,q,l]
    calc
      z*v^2-z*u*v = -(z*v*(u-v)) := by ring
      _ = _ := by rw [hw]; ring
  have hA : p+s-2*q = m*(m*a) := by
    dsimp [p,s,q,a]
    calc
      z*u^2+z*v^2-2*(z*u*v) = z*(u-v)^2 := by ring
      _ = _ := by rw [hw]; ring
  have hp : p*s=q*q := by dsimp [p,s,q]; ring
  change (t*m^2) ∣ z*((c*p+t*D p)*(c*s+t*D s)-(c*q+t*D q)^2)
  refine ⟨z * (extra D c t k l + extra D c t q a), ?_⟩
  have hExtra : extra D c t p s - extra D c t q q =
      m^2*(extra D c t k l + extra D c t q a) := by
    calc
      _ = extra D c t (p-q) (s-q) + extra D c t q (p+s-2*q) := by
        simp only [extra, map_sub, map_add, show (2:R)*q = q+q by ring]
        ring
      _ = _ := by rw [hK,hL,hA]; simp only [extra, scale]; ring
  calc
    _ = z*(c^2*(p*s-q*q)+t*(extra D c t p s-extra D c t q q)) := by
      rw [pow_two (c*q+t*D q), keep_or_cut, keep_or_cut]; ring
    _ = _ := by rw [hp,hExtra]; ring

/-- Root weight is `z^(size-1)`. Wedge gives multiplication, and joining
    two wedge roots under a fresh root uses `z*x + t*D x` per child. -/
theorem wedge_round_gap (D : R →+ R) (t z m a b : R)
    (scale : ∀ x, D (m*x) = m*D x) (h : m ∣ a-b) :
    (t*m^2) ∣
      ((z*a^2 + t*D (a^2))*(z*b^2 + t*D (b^2)) -
        (z*(a*b) + t*D (a*b))^2) := by
  simpa using lift_order D z t 1 m a b scale h

/-- At the final round, use a bridge edge instead of a new root.
    The uncut-bridge contributions are identical and cancel. -/
theorem bridge_gap (D : R →+ R) (t z m a b : R)
    (scale : ∀ x, D (m*x) = m*D x) (h : m ∣ a-b) :
    (t*m^2) ∣
      (D (z*(a^2*b^2)) + t*(D (a^2)*D (b^2)) -
       (D (z*((a*b)^2)) + t*(D (a*b))^2)) := by
  have hCore : m^2 ∣ D (a^2)*D (b^2) - (D (a*b))^2 := by
    simpa using lift_order D 0 1 1 m a b scale h
  obtain ⟨q,hq⟩ := hCore
  refine ⟨q, ?_⟩
  calc
    _ = t * (D (a^2)*D (b^2) - (D (a*b))^2) := by
      rw [show a^2*b^2 = (a*b)^2 by ring]
      ring
    _ = _ := by rw [hq]; ring

#print axioms lift_order
#print axioms wedge_round_gap
#print axioms bridge_gap
end SmallCutTwins
