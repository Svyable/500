import WhiteTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Real Filter
open scoped BigOperators

namespace White241Cosine
noncomputable section

/-- Shifted integer grid: indices 0,...,2L-1 have coordinates -L,...,L-1. -/
def C (L : ℕ) (a : ℝ) (i : ℕ) : ℝ := Real.cos (a * ((i : ℝ) - L))

/-- Telescoping the sine addition formula, so no DFT or limiting argument is needed. -/
theorem telescoping (a b : ℝ) (n : ℕ) :
    2 * Real.sin (a/2) * (∑ i ∈ range n, Real.cos (a*i-b)) =
      Real.sin (a*n-b-a/2) - Real.sin (-b-a/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
    have h : a * ((n:ℝ)+1) - b - a/2 = (a*n-b)+a/2 := by ring
    rw [h, show a*n-b-a/2 = (a*n-b)-a/2 by ring, Real.sin_add, Real.sin_sub]
    ring

theorem grid_sum (L : ℕ) (a : ℝ) :
    Real.sin (a/2) * (∑ i ∈ range (2*L), C L a i) =
      Real.sin (a*L) * Real.cos (a/2) := by
  have h := telescoping a (a*L) (2*L)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  have he : (∑ i ∈ range (2*L), Real.cos (a*i-a*L)) =
      ∑ i ∈ range (2*L), C L a i := by
    apply sum_congr rfl
    intro i _
    unfold C
    congr 1; ring
  rw [he, show a*(2*(L:ℝ))-a*L-a/2 = a*L-a/2 by ring,
    show -(a*L)-a/2 = -(a*L+a/2) by ring,
    Real.sin_neg, Real.sin_sub, Real.sin_add] at h
  nlinarith

theorem grid_zero (L : ℕ) (a : ℝ)
    (hs : Real.sin (a*L) = 0) (hn : Real.sin (a/2) ≠ 0) :
    (∑ i ∈ range (2*L), C L a i) = 0 := by
  have h := grid_sum L a
  rw [hs, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hn

def freq (L j : ℕ) : ℝ := Real.pi * (4*(j:ℝ)+3) / (2*L)

theorem freq_mul (L j : ℕ) (hL : 0 < L) :
    freq L j * L = (2*(j:ℝ)+1) * Real.pi + Real.pi/2 := by
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  unfold freq
  field_simp
  ring

theorem freq_sin (L j : ℕ) (hL : 0 < L) :
    Real.sin (freq L j * L) = -1 := by
  rw [freq_mul L j hL, show (2*(j:ℝ)+1)*Real.pi+Real.pi/2 =
      Real.pi/2 + j*(2*Real.pi) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem freq_pos (L j : ℕ) (hL : 0 < L) : 0 < freq L j := by
  unfold freq
  positivity

theorem freq_lt_pi (L j : ℕ) (hL : 1000 ≤ L) (hj : j < 60) :
    freq L j < Real.pi := by
  have h : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold freq
  rw [div_lt_iff₀ (by positivity)]
  have hj' : (j:ℝ) < 60 := by exact_mod_cast hj
  have hL' : (1000:ℝ) ≤ L := by exact_mod_cast hL
  nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show 0 < 2*(L:ℝ)-(4*j+3) by linarith)]

theorem sine_half_ne {a : ℝ} (ha : 0 < a) (hb : a < 2*Real.pi) :
    Real.sin (a/2) ≠ 0 :=
  ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem grid_orth (L j k : ℕ) (hL : 1000 ≤ L) (hj : j < 60) (hk : k < 60) :
    (∑ i ∈ range (2*L), C L (freq L j) i * C L (freq L k) i) =
      if j=k then (L:ℝ) else 0 := by
  have hl : 0 < L := by omega
  have ha := freq_pos L j hl
  have hb := freq_pos L k hl
  have ha' := freq_lt_pi L j hL hj
  have hb' := freq_lt_pi L k hL hk
  have hs : Real.sin ((freq L j + freq L k)*L) = 0 := by
    rw [add_mul, freq_mul L j hl, freq_mul L k hl,
      show (2*(j:ℝ)+1)*Real.pi+Real.pi/2+
        ((2*(k:ℝ)+1)*Real.pi+Real.pi/2) = ((2*j+2*k+3:ℕ):ℝ)*Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hplus := grid_zero L (freq L j + freq L k) hs
    (sine_half_ne (by linarith) (by linarith))
  have hprod : 2 * (∑ i ∈ range (2*L), C L (freq L j) i * C L (freq L k) i) =
      (∑ i ∈ range (2*L), C L (freq L j + freq L k) i) +
      ∑ i ∈ range (2*L), C L (freq L j - freq L k) i := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold C
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  rw [hplus, zero_add] at hprod
  by_cases h : j=k
  · subst k
    simp only [sub_self, C, zero_mul, Real.cos_zero, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] at hprod
    simp [C]
    linarith
  · have hdiff : Real.sin ((freq L j-freq L k)*L) = 0 := by
      rw [sub_mul, freq_mul L j hl, freq_mul L k hl,
        show (2*(j:ℝ)+1)*Real.pi+Real.pi/2-
          ((2*(k:ℝ)+1)*Real.pi+Real.pi/2) =
            ((2*(j:ℤ)-2*k:ℤ):ℝ)*Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    have hne : freq L j ≠ freq L k := by
      intro he
      have he' := congrArg (fun x : ℝ => x*(L:ℝ)) he
      rw [freq_mul L j hl, freq_mul L k hl] at he'
      have hcast : (j:ℝ) ≠ k := by exact_mod_cast h
      apply hcast
      have hzero : ((j:ℝ)-k)*Real.pi = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right Real.pi_ne_zero)
    have hsn : Real.sin ((freq L j-freq L k)/2) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show (freq L j-freq L k)/2 = -((freq L k-freq L j)/2) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (sine_half_ne (by linarith) (by linarith))
      · exact sine_half_ne (by linarith) (by linarith)
    rw [grid_zero L _ hdiff hsn] at hprod
    simp [h]; linarith

/-- A deliberately small coefficient: no optimization or floating point needed. -/
def w (j : ℕ) : ℝ := 5 / (4*(4*(j:ℝ)+3))

theorem w_nonneg (j : ℕ) : 0 ≤ w j := by unfold w; positivity

/-- Elementary lower cotangent bound, from cos x≥1−x²/2 and sin x≤x. -/
theorem cot_lower (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    1/x-x/2 ≤ Real.cos x / Real.sin x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (lt_trans (by linarith : x<1)
    (by linarith [Real.pi_gt_three]))
  have hsl := (Real.sin_lt hx).le
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (show 0 < x/2 by positivity)
    (by linarith [Real.pi_gt_three])
  have hsin2 := (Real.sin_lt (show 0 < x/2 by positivity)).le
  have hcos : 1 - x^2/2 ≤ Real.cos x := by
    rw [show x = x/2+x/2 by ring, Real.cos_add]
    nlinarith [Real.sin_sq_add_cos_sq (x/2), sq_nonneg (Real.sin (x/2)),
      mul_nonneg (sub_nonneg.mpr hsin2) (add_nonneg hs2.le (show 0 ≤ x/2 by positivity))]
  have hcoef : 0 ≤ 1/x-x/2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity : 0 < (2:ℝ)) hx]
    nlinarith
  rw [le_div_iff₀ hs]
  calc (1/x-x/2)*Real.sin x ≤ (1/x-x/2)*x := mul_le_mul_of_nonneg_left hsl hcoef
    _ = 1-x^2/2 := by field_simp
    _ ≤ Real.cos x := hcos

theorem grid_mean_bound (L j : ℕ) (hL : 1000 ≤ L) (hj : j<60) :
    (∑ i ∈ range (2*L), C L (freq L j) i) / L ≤
      -(14 / (11*(4*(j:ℝ)+3))) + (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) := by
  have hl : 0 < L := by omega
  have hlr : (0:ℝ) < L := by exact_mod_cast hl
  let x : ℝ := freq L j/2
  have hx : 0 < x := by unfold x; positivity [freq_pos L j hl]
  have hx1 : x < 1 := by
    have hj' : (j:ℝ) < 60 := by exact_mod_cast hj
    have hL' : (1000:ℝ) ≤ L := by exact_mod_cast hL
    have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d6]
    dsimp [x, freq]
    have hmul := mul_lt_mul_of_pos_right hp (show 0 < 4*(j:ℝ)+3 by positivity)
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have h := grid_sum L (freq L j)
  rw [freq_sin L j hl] at h
  change Real.sin x * _ = -1 * Real.cos x at h
  have hmean : (∑ i ∈ range (2*L), C L (freq L j) i) =
      -(Real.cos x / Real.sin x) := by
    rw [← neg_div, eq_div_iff (ne_of_gt hs)]
    nlinarith
  rw [hmean]
  have hc := cot_lower x hx hx1
  have hp : Real.pi < 22/7 := by linarith [Real.pi_lt_d6]
  have rpos : 0 < (4*(j:ℝ)+3) := by positivity
  have h1 : 14/(11*(4*(j:ℝ)+3)) ≤ (1/x)/L := by
    rw [show (1/x)/L = 4/(Real.pi*(4*(j:ℝ)+3)) by
      dsimp [x, freq]; field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hp rpos]
  have h2 : (x/2)/L ≤ (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) := by
    rw [show (x/2)/L = Real.pi*(4*(j:ℝ)+3)/(8*(L:ℝ)^2) by
      dsimp [x, freq]; field_simp; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp.le rpos.le) (by positivity)
  have h3 := (div_le_div_iff_of_pos_right hlr).2 hc
  rw [sub_div] at h3
  rw [neg_div]
  linarith

/-- Generic finite scalar product. -/
def dot (L : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ i ∈ range (2*L), f i*g i

def one : ℕ → ℝ := fun _ => 1

def testModes (L n : ℕ) (weights frequencies : ℕ → ℝ) (i : ℕ) : ℝ :=
  1 + ∑ j ∈ range n, weights j*C L (frequencies j) i

def test (L : ℕ) : ℕ → ℝ := testModes L 60 w (freq L)

theorem dot_comm (L : ℕ) (f g : ℕ → ℝ) : dot L f g = dot L g f := by
  unfold dot
  apply sum_congr rfl
  intro i _
  ring

theorem dot_testModes (L n : ℕ) (weights frequencies f : ℕ → ℝ) :
    dot L f (testModes L n weights frequencies) = dot L f one +
      ∑ j ∈ range n, weights j*dot L f (C L (frequencies j)) := by
  unfold dot testModes one
  simp only [mul_one, mul_add]
  rw [sum_add_distrib]
  apply congrArg (fun x : ℝ => (∑ i ∈ range (2*L), f i)+x)
  calc
    (∑ i ∈ range (2*L), f i*(∑ j ∈ range n, weights j*C L (frequencies j) i)) =
        ∑ i ∈ range (2*L), ∑ j ∈ range n, f i*(weights j*C L (frequencies j) i) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
    _ = ∑ j ∈ range n, ∑ i ∈ range (2*L), f i*(weights j*C L (frequencies j) i) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring

theorem dot_test (L : ℕ) (f : ℕ → ℝ) :
    dot L f (test L) = dot L f one +
      ∑ j ∈ range 60, w j*dot L f (C L (freq L j)) :=
  dot_testModes L 60 w (freq L) f

theorem test_norm (L : ℕ) (hL : 1000 ≤ L) :
    dot L (test L) (test L) =
      2*L + ∑ j ∈ range 60,
        (2*w j*(∑ i ∈ range (2*L), C L (freq L j) i) + L*(w j)^2) := by
  rw [dot_test, dot_comm L (test L) one, dot_test]
  have hconst : dot L one one = 2*L := by simp [dot, one]
  have hmean (j : ℕ) : dot L one (C L (freq L j)) =
      ∑ i ∈ range (2*L), C L (freq L j) i := by simp [dot, one]
  have hmode (j : ℕ) (hj : j∈range 60) :
      dot L (test L) (C L (freq L j)) =
        (∑ i ∈ range (2*L), C L (freq L j) i)+L*w j := by
    rw [dot_comm L (test L), dot_test, dot_comm L (C L (freq L j)) one, hmean]
    congr 1
    have hh : ∀ k ∈ range 60, dot L (C L (freq L j)) (C L (freq L k)) =
        if j=k then (L:ℝ) else 0 := by intro k hk; exact grid_orth L j k hL (mem_range.1 hj) (mem_range.1 hk)
    rw [sum_congr rfl fun k hk => by rw [hh k hk]]
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq, ite_eq_left hj]
    ring
  have hmodes : (∑ j ∈ range 60, w j*dot L (test L) (C L (freq L j))) =
      ∑ j ∈ range 60, w j*((∑ i ∈ range (2*L), C L (freq L j) i)+L*w j) :=
    sum_congr rfl fun j hj => by rw [hmode j hj]
  rw [hconst, hmodes]
  simp_rw [hmean]
  rw [add_assoc, ← sum_add_distrib]
  apply congrArg (fun x : ℝ => 2*(L:ℝ)+x)
  apply sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem norm_upper (L : ℕ) (hL : 1000 ≤ L) :
    dot L (test L) (test L) ≤ (1000/573:ℝ)*L := by
  have hlr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlr' : (1000:ℝ) ≤ L := by exact_mod_cast hL
  have hl2 : (1000000:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  rw [test_norm L hL]
  have hper (j:ℕ) (hj:j∈range 60) :
      2*w j*(∑ i ∈ range (2*L), C L (freq L j) i) + L*(w j)^2 ≤
        (L:ℝ)* (-(35/11-25/16)/(4*(j:ℝ)+3)^2 + (55/56:ℝ)/1000000) := by
    have hh := grid_mean_bound L j hL (mem_range.1 hj)
    rw [div_le_iff₀ hlr] at hh
    have hw := w_nonneg j
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*w j by positivity)
    have hexp : 2*w j*((-(14/(11*(4*(j:ℝ)+3)))+
        (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2))*L)+L*(w j)^2 =
        (L:ℝ)* (-(35/11-25/16)/(4*(j:ℝ)+3)^2 + (55/56:ℝ)/(L:ℝ)^2) := by
      unfold w
      field_simp
      ring
    have hrest : (55/56:ℝ)/(L:ℝ)^2 ≤ (55/56:ℝ)/1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl2
    calc
      _ ≤ 2*w j*((-(14/(11*(4*(j:ℝ)+3)))+
        (22/7)*(4*(j:ℝ)+3)/(8*(L:ℝ)^2))*L)+L*(w j)^2 := by linarith
      _ = (L:ℝ)* (-(35/11-25/16)/(4*(j:ℝ)+3)^2 + (55/56:ℝ)/(L:ℝ)^2) := hexp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hlr.le
        linarith
  calc 2*(L:ℝ) + _ ≤ 2*L + ∑ j ∈ range 60,
      (L:ℝ)* (-(35/11-25/16)/(4*(j:ℝ)+3)^2 + (55/56:ℝ)/1000000) :=
        by gcongr with j hj; exact hper j hj
    _ = (L:ℝ)*(2+∑ j ∈ range 60,
       (-(35/11-25/16)/(4*(j:ℝ)+3)^2 + (55/56:ℝ)/1000000)) := by rw [mul_add, mul_sum]; ring
    _ ≤ _ := by
      rw [mul_comm (1000/573:ℝ)]
      apply mul_le_mul_of_nonneg_left _ hlr.le
      norm_num [sum_range_succ]

theorem projectionModes (L n : ℕ) (weights frequencies f : ℕ → ℝ)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M)
    (hw : ∀ j ∈ range n, 0 ≤ weights j)
    (hmass : dot L f one = M)
    (hpositive : ∀ j ∈ range n, 0 ≤ dot L f (C L (frequencies j)))
    (hnorm : dot L (testModes L n weights frequencies) (testModes L n weights frequencies) ≤ (L:ℝ)/c) :
    c*M^2 ≤ (L:ℝ)*dot L f f := by
  have hC : M ≤ dot L f (testModes L n weights frequencies) := by
    rw [dot_testModes, hmass]
    exact le_add_of_nonneg_right (sum_nonneg fun j hj => mul_nonneg (hw j hj) (hpositive j hj))
  have hCS : (dot L f (testModes L n weights frequencies))^2 ≤ dot L f f * dot L (testModes L n weights frequencies) (testModes L n weights frequencies) := by
    unfold dot
    simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq (range (2*L)) f (testModes L n weights frequencies)
  have h0 : 0 ≤ dot L f f := by unfold dot; exact sum_nonneg fun i _ => mul_self_nonneg _
  have h := (pow_le_pow_left₀ hM hC 2).trans
    (hCS.trans (mul_le_mul_of_nonneg_left hnorm h0))
  have hh := mul_le_mul_of_nonneg_right h hc.le
  rw [show dot L f f*((L:ℝ)/c)*c = (L:ℝ)*dot L f f by
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hc), mul_comm]] at hh
  simpa [mul_comm] using hh

theorem projection (L : ℕ) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hL : 1000 ≤ L) (hmass : dot L f one = M)
    (hpositive : ∀ j ∈ range 60, 0 ≤ dot L f (C L (freq L j))) :
    (573/1000:ℝ)*M^2 ≤ (L:ℝ)*dot L f f :=
  projectionModes L 60 w (freq L) f (573/1000) M (by norm_num)
    hM (fun j _ => w_nonneg j) hmass hpositive (by
      change dot L (test L) (test L) ≤ (L:ℝ)/(573/1000)
      rw [show (L:ℝ)/(573/1000) = (1000/573:ℝ)*L by ring]
      exact norm_upper L hL)

open White241Transfer

variable {ι : Type*}

def dIdx (L : ℕ) (σ : ι → ℕ) (p q : ι) : ℕ := L + σ p - σ q

def diffCnt (P : Finset ι) (σ : ι → ℕ) (L n : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if dIdx L σ p q = n then 1 else 0

theorem dIdx_lt {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) {p q : ι} (hp : p∈P) (hq : q∈P) :
    dIdx L σ p q < 2*L := by
  unfold dIdx
  have := hσ p hp
  have := hσ q hq
  omega

theorem dIdx_cast {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) {p q : ι} (hq : q∈P) :
    ((dIdx L σ p q:ℕ):ℝ)-L = (σ p:ℝ)-σ q := by
  have hq' := hσ q hq
  unfold dIdx
  rw [Nat.cast_sub (by omega), Nat.cast_add]
  ring

theorem dot_diffCnt {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) (F : ℕ → ℝ) :
    dot L (diffCnt P σ L) F =
      ∑ p ∈ P, ∑ q ∈ P, F (dIdx L σ p q) := by
  unfold dot diffCnt
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_range.2 (dIdx_lt hσ hp hq))]

theorem diff_mass {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) :
    dot L (diffCnt P σ L) one = (P.card:ℝ)^2 := by
  rw [dot_diffCnt hσ]
  simp [one, pow_two]

/-- Finite cosine coefficient of an autocorrelation is an explicit sum of squares. -/
theorem diff_positive {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) (a : ℝ) :
    0 ≤ dot L (diffCnt P σ L) (C L a) := by
  rw [dot_diffCnt hσ]
  have he : (∑ p ∈ P, ∑ q ∈ P, C L a (dIdx L σ p q)) =
      (∑ p ∈ P, Real.cos (a*σ p))^2 + (∑ p ∈ P, Real.sin (a*σ p))^2 := by
    simp only [pow_two, sum_mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    rw [C, dIdx_cast hσ hq, mul_sub, Real.cos_sub]
  rw [he]
  positivity

/-- Difference pair regrouping, then the exact middle-index exchange from
    difference collisions to sum collisions. -/
theorem diff_energy {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hσ : ∀ p ∈ P, σ p + 1 ≤ L) :
    dot L (diffCnt P σ L) (diffCnt P σ L) = quadEnergy P σ := by
  rw [dot_diffCnt hσ]
  unfold diffCnt quadEnergy
  apply sum_congr rfl
  intro p hp
  rw [sum_congr rfl fun q _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  apply sum_congr rfl
  intro p' hp'
  apply sum_congr rfl
  intro q' hq'
  have hp0 := hσ p hp
  have hq0 := hσ q hq
  have hp'0 := hσ p' hp'
  have hq'0 := hσ q' hq'
  have he : dIdx L σ p' q = dIdx L σ p q' ↔
      σ p + σ q = σ p' + σ q' := by unfold dIdx; omega
  simp only [he]

theorem discrete_energy_bound {P : Finset ι} {σ : ι → ℕ} {L : ℕ}
    (hL : 1000 ≤ L) (hσ : ∀ p ∈ P, σ p + 1 ≤ L) :
    (573/1000:ℝ)*(P.card:ℝ)^4 ≤ (L:ℝ)*quadEnergy P σ := by
  have h := projection L (diffCnt P σ L) ((P.card:ℝ)^2) (by positivity)
    hL (diff_mass hσ) (fun j _ => diff_positive hσ _)
  rw [diff_energy hσ] at h
  convert h using 1; ring

open Erdos241Counting

theorem cosine_transfer {N u : ℕ} {A : Finset ℕ} (hN : 1000 ≤ N)
    (hA : A ⊆ Icc 1 N) (hB : IsBr 3 A) (hu : 1 ≤ u) (hm : A.Nonempty) :
    (573/1000:ℝ) * (A.card:ℝ)^3*u ≤
      2*((N:ℝ)+u+1)*(u+nearPairs A u) := by
  apply transfer_bound_of_quad_lower hB hu hm
  have hσ : ∀ p ∈ cells A u, pos p + 1 ≤ N+u+1 := by
    intro p hp
    simp only [cells, mem_product, mem_range] at hp
    have := (mem_Icc.1 (hA hp.1)).2
    simp only [pos]; omega
  have h := discrete_energy_bound (show 1000 ≤ N+u+1 by omega) hσ
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Unconditional strictly stronger than Green's cube coefficient. The
    finite cosine projection is not claimed to match White's sharper bound. -/
theorem greenWhiteInput_cosine : GreenWhiteInput (573/1000) :=
  greenWhiteInput_of_eventually (by norm_num) fun _ hδ hδ1 =>
    eventually_cube_of_transfer (@cosine_transfer) hδ hδ1

theorem cosine_coefficient_lt_green :
    (2/(573/1000):ℝ)^((1:ℝ)/3) < ((7/2):ℝ)^((1:ℝ)/3) :=
  Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

end
end White241Cosine

#print axioms White241Cosine.cosine_transfer
#print axioms White241Cosine.greenWhiteInput_cosine
#print axioms White241Cosine.cosine_coefficient_lt_green
#print axioms White241Cosine.grid_orth
#print axioms White241Cosine.grid_mean_bound
#print axioms White241Cosine.norm_upper
#print axioms White241Cosine.projection
#print axioms White241Cosine.diff_mass
#print axioms White241Cosine.diff_positive
#print axioms White241Cosine.diff_energy
#print axioms White241Cosine.discrete_energy_bound
