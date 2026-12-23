import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Regular
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [Fintype J]

-- The centered codegree has nonnegative third moment, for arbitrary
-- finite weighted kernels (square-root weights may be absorbed into f).
private theorem gram (a : I → ℝ) (f : I → J → ℝ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (∑ k, f i k * f j k)^n := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    have H := sum_nonneg (s := univ) fun k _ => ih (fun i => a i * f i k)
    rw [sum_comm] at H
    apply le_trans H
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [pow_succ,← mul_assoc,mul_sum]
    exact sum_le_sum fun k _ => le_of_eq (by ring)

/-- m is the centered C4 moment. d and t are the normalized common
neighborhood weights for a random pair and a random triple. -/
theorem moments (a : I → ℝ) (f : I → J → ℝ) (d : I → I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i j, 0 ≤ d i j)
    (reprD : ∀ i j, d i j - 1 = ∑ k, f i k * f j k) :
    let E := fun g : ℝ → ℝ => ∑ i, ∑ j, a i * a j * g (d i j)
    E (fun z => 3*z^2 - 3*z + 1) ≤ E (fun z => z^3) ∧
    E (fun z => 12*z^2 - 16*z) ≤ E (fun z => z^4) := by
  intro E
  constructor
  · apply sub_nonneg.mp
    unfold E
    simp only [← sum_sub_distrib]
    apply le_trans (gram a f 3)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => le_of_eq ?_
    rw [← reprD]
    ring
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i) (ha j))
    nlinarith only [mul_nonneg (mul_nonneg (hd i j) (sq_nonneg (d i j - 2)))
      (show 0 ≤ d i j + 4 by linarith [hd i j])]

theorem triple (t : ℝ) (h : 0 ≤ t) : 8*t^2 - 16*t ≤ t^3 := by
  nlinarith only [mul_nonneg h (sq_nonneg (t-4))]

def blue (b m k l n : ℝ) :=
  (9625927680 + 1038090240*b)*m + 1384120320*b^2*(k-1) +
    62914560*b^4*(l-1) + 41943040*b^5*(n-1)

def slope (b : ℝ) :=
  9625927680 + 1038090240*b + 4152360960*b^2 + 754974720*b^4 + 1006632960*b^5

def excess (b m k l n r : ℝ) := b^4 * (blue b m k l n + 13872660480*r)

theorem tangent (b m k l n : ℝ) (hb : 0 ≤ b)
    (hk : 1+3*m ≤ k) (hl : 12*(1+m)-16 ≤ l) (hn : 8*k-16 ≤ n) :
    slope b * (m-1) ≤ blue b m k l n - blue b 1 4 8 16 := by
  unfold slope blue
  have h : 16+24*(m-1) ≤ n := by linarith
  linarith only [mul_le_mul_of_nonneg_left hk (pow_nonneg hb 2),
    mul_le_mul_of_nonneg_left hl (pow_nonneg hb 4),
    mul_le_mul_of_nonneg_left h (pow_nonneg hb 5)]

/-- Near the optimum, even unrestricted split sizes cannot improve
the binary model under the stated moment and reflection conditions. -/
theorem binary_min (b m k l n r : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hk : 1+3*m ≤ k) (hl : 12*(1+m)-16 ≤ l) (hn : 8*k-16 ≤ n)
    (hr : -1 ≤ r) (hc : -m ≤ r) :
    excess b 1 4 8 16 (-1) + 2610954240*b^4*|m-1| ≤ excess b m k l n r := by
  have lo : 2610954240 ≤ slope b := by
    unfold slope
    linarith [pow_nonneg hb 2,pow_nonneg hb 4,pow_nonneg hb 5]
  have hi : slope b ≤ 11261706240 := by
    unfold slope
    linarith [pow_le_pow_left₀ hb hb' 2,pow_le_pow_left₀ hb hb' 4,pow_le_pow_left₀ hb hb' 5]
  have H := tangent b m k l n hb hk hl hn
  have aux : blue b 1 4 8 16 + 13872660480*(-1) + 2610954240*|m-1| ≤
      blue b m k l n + 13872660480*r := by
    rcases le_total 1 m with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h)]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)]
  unfold excess
  linarith only [mul_le_mul_of_nonneg_left aux (pow_nonneg hb 4)]


def unsplit (b : ℝ) :=
  41943040*b^9 + 62914560*b^8 + 1384120320*b^6 + 1063256064*b^5 +
  13778288640*b^4 + 35295068160*b^3 + 232595128320*b^2 + 642672230400*b +
  568560975872 + 16515072000*(1-b)^4 + 33030144000*(1-b)^3 +
  241780654080*(1-b)^2 + 362010378240*(1-b) + 458458398720

def model (b m k l n r : ℝ) := unsplit b + excess b m k l n r

theorem high (b m k l n r : ℝ) (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (hm : 0 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 1 ≤ n) (hr : -1 ≤ r) :
    1657576751104 ≤ model b m k l n r := by
  let x := b - 1/2
  have hx : 0 ≤ x := by unfold x; linarith
  have hb0 : 0 ≤ b := by linarith
  have hk0 := sub_nonneg.mpr hk
  have hl0 := sub_nonneg.mpr hl
  have hn0 := sub_nonneg.mpr hn
  have a : 0 ≤ blue b m k l n := by unfold blue; positivity
  have c : 0 ≤ 604160655360 - 24670371840*x := by unfold x; linarith
  have e : unsplit b - 13872660480*b^4 = 1657576751104 +
      41943040*x^9 + 251658240*x^8 + 629145600*x^7 + 2264924160*x^6 +
      5986320384*x^5 + 24709693440*x^4 + (604160655360-24670371840*x)*x^2 +
      265467494400*x := by unfold unsplit x; ring
  have h : 1657576751104 ≤ unsplit b - 13872660480*b^4 := by
    rw [e]
    linarith only [pow_nonneg hx 9,pow_nonneg hx 8,pow_nonneg hx 7,pow_nonneg hx 6,
      pow_nonneg hx 5,pow_nonneg hx 4,mul_nonneg c (sq_nonneg x),hx]
  unfold model excess
  linarith only [h,mul_nonneg (sq_nonneg (b^2)) a,
    mul_le_mul_of_nonneg_left hr (sq_nonneg (b^2))]

theorem dominates (b m k l n r : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : 0 ≤ m) (hk : 1+3*m ≤ k) (hl : 12*(1+m)-16 ≤ l) (hl' : 1 ≤ l)
    (hn : 8*k-16 ≤ n) (hn' : 1 ≤ n) (hr : -1 ≤ r) (hc : -m ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ model t 1 4 8 16 (-1) ≤ model b m k l n r := by
  rcases le_total b (1/2) with h|h
  · refine ⟨b,hb,h,?_⟩
    unfold model
    linarith only [binary_min b m k l n r hb h hk hl hn hr hc,
      mul_nonneg (pow_nonneg hb 4) (abs_nonneg (m-1))]
  · refine ⟨1/4,by norm_num,by norm_num,?_⟩
    apply le_trans _ (high b m k l n r h hb' hm (by linarith) hl' hn' hr)
    norm_num [model,unsplit,excess,blue]

#print axioms moments
#print axioms triple
#print axioms binary_min
#print axioms dominates
end
end Regular
