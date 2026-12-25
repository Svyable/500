/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.Area
import Mathlib.Tactic.LinearCombination

namespace Erdos106.Sq

noncomputable def span (q : Sq) : ℝ := |q.c| + |q.s|
noncomputable def tilt (q : Sq) : ℝ := min |q.c| |q.s|

theorem abs_c_le_one (q : Sq) : |q.c| ≤ 1 := by
  nlinarith [q.unit, sq_nonneg q.s, sq_abs q.c, abs_nonneg q.c]

theorem abs_s_le_one (q : Sq) : |q.s| ≤ 1 := by
  nlinarith [q.unit, sq_nonneg q.c, sq_abs q.s, abs_nonneg q.s]

theorem span_ge_one (q : Sq) : 1 ≤ q.span := by
  have ha := abs_nonneg q.c
  have hb := abs_nonneg q.s
  have hab := mul_nonneg ha hb
  have hs : q.span ^ 2 ≥ 1 := by
    unfold span
    nlinarith [q.unit, sq_abs q.c, sq_abs q.s]
  have hp : 0 ≤ q.span := add_nonneg ha hb
  nlinarith

theorem span_le_two (q : Sq) : q.span ≤ 2 := by
  unfold span; linarith [q.abs_c_le_one, q.abs_s_le_one]

theorem span_le_one_add_tilt (q : Sq) : q.span ≤ 1 + q.tilt := by
  unfold span tilt
  rcases le_total |q.c| |q.s| with h | h
  · rw [min_eq_left h]; linarith [q.abs_s_le_one]
  · rw [min_eq_right h]; linarith [q.abs_c_le_one]

def localPoint (q : Sq) (u v : ℝ) : ℝ × ℝ :=
  (q.o.1 + q.c*u - q.s*v, q.o.2 + q.s*u + q.c*v)

theorem u_localPoint (q : Sq) (u v : ℝ) : q.u (q.localPoint u v) = u := by
  simp [Sq.u, localPoint]
  linear_combination u * q.unit

theorem v_localPoint (q : Sq) (u v : ℝ) : q.v (q.localPoint u v) = v := by
  simp [Sq.v, localPoint]
  linear_combination v * q.unit

theorem localPoint_uv (q : Sq) (p : ℝ × ℝ) : q.localPoint (q.u p) (q.v p) = p := by
  apply Prod.ext
  · simp [localPoint, Sq.u, Sq.v]
    linear_combination (p.1-q.o.1)*q.unit
  · simp [localPoint, Sq.u, Sq.v]
    linear_combination (p.2-q.o.2)*q.unit

theorem abs_x_closed (q : Sq) (p : ℝ × ℝ) (hp : p ∈ q.closed) :
    |p.1-q.o.1| ≤ q.d*q.span/2 := by
  change |q.u p| ≤ q.d/2 ∧ |q.v p| ≤ q.d/2 at hp
  have he : p.1-q.o.1 = q.c*q.u p-q.s*q.v p := by
    have e := congrArg Prod.fst (q.localPoint_uv p)
    simp [localPoint] at e
    linarith
  rw [he]
  calc
    _ ≤ |q.c*q.u p| + |q.s*q.v p| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (q.c*q.u p) (-(q.s*q.v p))
    _ ≤ |q.c| * (q.d/2)+|q.s| * (q.d/2) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _))
    _ = _ := by unfold span; ring

theorem abs_y_closed (q : Sq) (p : ℝ × ℝ) (hp : p ∈ q.closed) :
    |p.2-q.o.2| ≤ q.d*q.span/2 := by
  change |q.u p| ≤ q.d/2 ∧ |q.v p| ≤ q.d/2 at hp
  have he : p.2-q.o.2 = q.s*q.u p+q.c*q.v p := by
    have e := congrArg Prod.snd (q.localPoint_uv p)
    simp [localPoint] at e
    linarith
  rw [he]
  calc
    _ ≤ |q.s*q.u p| + |q.c*q.v p| := abs_add_le _ _
    _ ≤ |q.s| * (q.d/2)+|q.c| * (q.d/2) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _))
    _ = _ := by unfold span; ring

noncomputable def negLocal (r d : ℝ) : ℝ := if 0 ≤ r then -d/2 else d/2

theorem abs_negLocal {r d : ℝ} (hd : 0 ≤ d) : |negLocal r d| = d/2 := by
  unfold negLocal
  split_ifs
  · rw [show -d/2 = -(d/2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  · exact abs_of_nonneg (by positivity)

theorem mul_negLocal (r d : ℝ) : r*negLocal r d = -|r| * d/2 := by
  unfold negLocal
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

noncomputable def bottom (q : Sq) : ℝ := q.o.2 - q.d*q.span/2
noncomputable def bottomVertex (q : Sq) : ℝ × ℝ :=
  q.localPoint (negLocal q.s q.d) (negLocal q.c q.d)

theorem bottomVertex_closed (q : Sq) : q.bottomVertex ∈ q.closed := by
  change |q.u q.bottomVertex| ≤ q.d/2 ∧ |q.v q.bottomVertex| ≤ q.d/2
  simp only [bottomVertex, u_localPoint, v_localPoint, abs_negLocal q.nonneg, le_refl, and_self]

theorem bottomVertex_y (q : Sq) : q.bottomVertex.2 = q.bottom := by
  simp only [bottomVertex, localPoint, bottom, span, mul_negLocal]
  ring

theorem bottom_le_closed (q : Sq) (p : ℝ × ℝ) (hp : p ∈ q.closed) : q.bottom ≤ p.2 := by
  have h := (abs_le.mp (q.abs_y_closed p hp)).1
  unfold bottom
  linarith

theorem bottom_nonneg (q : Sq) (h : q.closed ⊆ unitSquare) : 0 ≤ q.bottom := by
  rw [← q.bottomVertex_y]
  exact (h q.bottomVertex_closed).2.2.1

theorem side_le_one (q : Sq) (h : q.closed ⊆ unitSquare) : q.d ≤ 1 := by
  let p := q.localPoint (-negLocal q.s q.d) (-negLocal q.c q.d)
  have hp : p ∈ q.closed := by
    change |q.u p| ≤ q.d/2 ∧ |q.v p| ≤ q.d/2
    simp only [p, u_localPoint, v_localPoint, abs_neg, abs_negLocal q.nonneg, le_refl, and_self]
  have hy : p.2 = q.o.2+q.d*q.span/2 := by
    simp only [p, localPoint, mul_neg, mul_negLocal, span]; ring
  have htop := (h hp).2.2.2
  rw [hy] at htop
  have hbot := q.bottom_nonneg h
  unfold bottom at hbot
  have hspan := mul_le_mul_of_nonneg_left q.span_ge_one q.nonneg
  linarith

noncomputable def radius (q : Sq) : ℝ := q.d/(2*q.span)

theorem inner_of_axisBox (q : Sq) (p : ℝ × ℝ)
    (hx : |p.1-q.o.1| < q.radius) (hy : |p.2-q.o.2| < q.radius) :
    p ∈ q.inner := by
  let m := max |p.1-q.o.1| |p.2-q.o.2|
  have hm : m < q.radius := max_lt hx hy
  have hs : 0 < q.span := lt_of_lt_of_le (by norm_num) q.span_ge_one
  have hr : q.span*q.radius = q.d/2 := by
    unfold radius
    field_simp
  have hlt := mul_lt_mul_of_pos_left hm hs
  rw [hr] at hlt
  change |q.u p| < q.d/2 ∧ |q.v p| < q.d/2
  constructor
  · calc
      _ ≤ |q.c| * |p.1-q.o.1| + |q.s| * |p.2-q.o.2| := by
        unfold Sq.u
        simpa only [abs_mul] using abs_add_le (q.c*(p.1-q.o.1)) (q.s*(p.2-q.o.2))
      _ ≤ |q.c| * m+|q.s| * m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = q.span*m := by unfold span; ring
      _ < _ := hlt
  · calc
      _ ≤ |q.s| * |p.1-q.o.1| + |q.c| * |p.2-q.o.2| := by
        unfold Sq.v
        simpa only [abs_mul, abs_neg] using abs_add_le (-q.s*(p.1-q.o.1)) (q.c*(p.2-q.o.2))
      _ ≤ |q.s| * m+|q.c| * m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      _ = q.span*m := by unfold span; ring
      _ < _ := hlt

theorem near_axis_vertical (q : Sq) (hin : q.closed ⊆ unitSquare)
    {dmin h δ : ℝ} (hd : dmin ≤ q.d) (hδ : 0 < δ) (ht : q.tilt ≤ δ)
    (hb : q.bottom ≤ h) (hsmall : h+2*δ < dmin/2) :
    |h+2*δ-q.o.2| < q.radius := by
  have hs : 0 < q.span := lt_of_lt_of_le (by norm_num) q.span_ge_one
  have hs1 := q.span_ge_one
  have hs2 := q.span_le_two
  have hs3 : q.span ≤ 1+δ := le_trans q.span_le_one_add_tilt (by linarith)
  have hd0 := q.nonneg
  have hd1 := q.side_le_one hin
  have hr : q.radius*(2*q.span) = q.d := by
    unfold radius
    exact div_mul_cancel₀ _ (by positivity)
  have hr0 : 0 ≤ q.radius := by unfold radius; positivity
  have hgap : q.d*q.span/2-q.radius ≤ δ := by
    have h1 : q.span-1 ≤ δ := by linarith
    have h2 : q.d*(q.span-1) ≤ δ := by
      calc
        _ ≤ 1*(q.span-1) := mul_le_mul_of_nonneg_right hd1 (by linarith)
        _ ≤ _ := by linarith
    have h3 : 2*q.radius ≤ q.d := by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hs1)]
    have h4 : 2*q.radius*(q.span-1) ≤ δ := by
      exact le_trans (mul_le_mul_of_nonneg_right h3 (by linarith)) h2
    nlinarith
  have hbelow : q.o.2-q.radius < h+2*δ := by
    unfold bottom at hb
    linarith
  have habove : h+2*δ < q.o.2+q.radius := by
    have hb0 := q.bottom_nonneg hin
    unfold bottom at hb0
    have h1 : q.radius ≤ q.d*q.span/2 := by
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hs1),
        mul_nonneg hd0 (sub_nonneg.mpr hs1)]
    have h2 : q.d/2 ≤ 2*q.radius := by
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hs2)]
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem mul_local_delta_nonneg {r d u : ℝ} (hu : |u| ≤ d/2) :
    0 ≤ r*(u-negLocal r d) := by
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  unfold negLocal
  split_ifs with h
  · exact mul_nonneg h (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (by linarith)

theorem tilted_shadow (q : Sq) {h δ : ℝ} (hδ : 0 < δ) (ht : δ < q.tilt)
    (p : ℝ × ℝ) (hp : p ∈ q.closed) (hb : 0 ≤ q.bottom) (hy : p.2 ≤ h) :
    |p.1-q.bottomVertex.1| ≤ 2*h/δ := by
  change |q.u p| ≤ q.d/2 ∧ |q.v p| ≤ q.d/2 at hp
  let a := q.u p-negLocal q.s q.d
  let b := q.v p-negLocal q.c q.d
  have hc : δ ≤ |q.c| := le_trans (le_of_lt ht) (min_le_left _ _)
  have hs : δ ≤ |q.s| := le_trans (le_of_lt ht) (min_le_right _ _)
  have ha0 : 0 ≤ q.s*a := mul_local_delta_nonneg hp.1
  have hb0 : 0 ≤ q.c*b := mul_local_delta_nonneg hp.2
  have he := congrArg Prod.snd (q.localPoint_uv p)
  have he' : p.2-q.bottom = q.s*a+q.c*b := by
    simp [localPoint] at he
    simp only [a,b,bottom,span,mul_sub,mul_negLocal]
    linarith
  have ha1 : q.s*a ≤ h := by linarith
  have hb1 : q.c*b ≤ h := by linarith
  have ha2 : δ*|a| ≤ h := by
    calc
      _ ≤ |q.s| * |a| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = q.s*a := by rw [← abs_mul, abs_of_nonneg ha0]
      _ ≤ _ := ha1
  have hb2 : δ*|b| ≤ h := by
    calc
      _ ≤ |q.c| * |b| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = q.c*b := by rw [← abs_mul, abs_of_nonneg hb0]
      _ ≤ _ := hb1
  have ha3 : |a| ≤ h/δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hb3 : |b| ≤ h/δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hx := congrArg Prod.fst (q.localPoint_uv p)
  have hx' : p.1-q.bottomVertex.1 = q.c*a-q.s*b := by
    simp [localPoint] at hx
    simp only [bottomVertex,localPoint,a,b]
    linarith
  rw [hx']
  calc
    _ ≤ |q.c*a| + |q.s*b| := abs_sub _ _
    _ ≤ 1*(h/δ)+1*(h/δ) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul q.abs_c_le_one ha3 (abs_nonneg _) zero_le_one)
        (mul_le_mul q.abs_s_le_one hb3 (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end Erdos106.Sq
