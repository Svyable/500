import FiniteCosineDual
open Finset Real Filter
open scoped BigOperators

namespace White241Cosine
noncomputable section

/-- The same projection test, without demanding orthogonality. -/
theorem modes_norm (L n : ℕ) (weights frequencies : ℕ → ℝ) :
    dot L (testModes L n weights frequencies) (testModes L n weights frequencies) =
      2*L + 2*(∑ j ∈ range n, weights j*dot L one (C L (frequencies j))) +
        ∑ j ∈ range n, ∑ k ∈ range n,
          weights j*weights k*dot L (C L (frequencies j)) (C L (frequencies k)) := by
  rw [dot_testModes, dot_comm L (testModes L n weights frequencies) one, dot_testModes]
  have hconst : dot L one one = 2*L := by simp [dot, one]
  have hmode (j : ℕ) :
      dot L (testModes L n weights frequencies) (C L (frequencies j)) =
        dot L one (C L (frequencies j)) + ∑ k ∈ range n,
          weights k*dot L (C L (frequencies j)) (C L (frequencies k)) := by
    rw [dot_comm L (testModes L n weights frequencies), dot_testModes,
      dot_comm L (C L (frequencies j)) one]
  simp_rw [hmode, mul_add, sum_add_distrib, hconst]
  have hinner : (∑ j ∈ range n, weights j*(∑ k ∈ range n,
        weights k*dot L (C L (frequencies j)) (C L (frequencies k)))) =
      ∑ j ∈ range n, ∑ k ∈ range n,
        weights j*weights k*dot L (C L (frequencies j)) (C L (frequencies k)) := by
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hinner]
  ring

def pHi : ℝ := 3141593/1000000
def pLo : ℝ := 3141592/1000000
def cosLo : ℝ := 1-(pHi/40)^2/2
def sinLo : ℝ := pLo/20-(pHi/20)^3/6
def K : ℝ := 33/25

theorem pHi_pos : 0 < pHi := by norm_num [pHi]
theorem pi_hi : Real.pi ≤ pHi := Real.pi_lt_d6.le
theorem pi_lo : pLo ≤ Real.pi := Real.pi_gt_d6.le
theorem cosLo_mem : 0 ≤ cosLo ∧ cosLo ≤ 1 := by norm_num [cosLo,pHi]
theorem sinLo_mem : 0 ≤ sinLo ∧ sinLo ≤ 1 := by norm_num [sinLo,pHi,pLo]

theorem coslo_le : cosLo ≤ Real.cos (Real.pi/40) := by
  have hp := pi_hi
  have hsin := (Real.sin_lt (by positivity : 0 < Real.pi/80)).le
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi/80 by positivity)
    (by linarith [Real.pi_pos])
  have hs2 : Real.sin (Real.pi/80)^2 ≤ (Real.pi/80)^2 :=
    pow_le_pow_left₀ hs.le hsin 2
  have hp2 := pow_le_pow_left₀ Real.pi_pos.le hp 2
  unfold cosLo
  rw [show Real.pi/40 = Real.pi/80+Real.pi/80 by ring, Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi/80)]

theorem sinlo_le : sinLo ≤ Real.sin (Real.pi/20) := by
  have h := Real.sin_ge_sub_cube (by positivity : 0 ≤ Real.pi/20)
  have hp3 := pow_le_pow_left₀ Real.pi_pos.le pi_hi 3
  unfold sinLo
  linarith [pi_lo, hp3]

def r (j : ℕ) : ℝ := 4*(j:ℝ)+61/20

def shiftFreq (L j : ℕ) : ℝ := Real.pi*r j/(2*L)
def shiftW (j : ℕ) : ℝ := K/r j

theorem r_ge (j : ℕ) : 3 ≤ r j := by unfold r; linarith [Nat.cast_nonneg (α:=ℝ) j]
theorem r_pos (j : ℕ) : 0 < r j := by linarith [r_ge j]
theorem r_lt (j : ℕ) (hj : j<300) : r j < 1200 := by
  unfold r
  -- integer j ≤299 is essential for the last mode
  have h' : (j:ℝ) ≤ 299 := by exact_mod_cast (show j ≤ 299 by omega)
  linarith

theorem shiftW_nonneg (j : ℕ) : 0 ≤ shiftW j := by unfold shiftW K; positivity [r_pos j]

theorem shift_mul (L j : ℕ) (hL : 0<L) :
    shiftFreq L j * L = (2*(j:ℝ)+1)*Real.pi + Real.pi/2 + Real.pi/40 := by
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
  unfold shiftFreq r
  field_simp
  ring

theorem shift_sin (L j : ℕ) (hL : 0<L) :
    Real.sin (shiftFreq L j*L) = -Real.cos (Real.pi/40) := by
  rw [shift_mul L j hL, show (2*(j:ℝ)+1)*Real.pi+Real.pi/2+Real.pi/40 =
    (Real.pi/40+Real.pi/2)+j*(2*Real.pi)+Real.pi by ring,
    Real.sin_add_pi, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two]

theorem shift_pair_sin (L j k : ℕ) (hL : 0<L) :
    Real.sin ((shiftFreq L j+shiftFreq L k)*L) = -Real.sin (Real.pi/20) := by
  rw [add_mul, shift_mul L j hL, shift_mul L k hL,
    show (2*(j:ℝ)+1)*Real.pi+Real.pi/2+Real.pi/40+
        ((2*(k:ℝ)+1)*Real.pi+Real.pi/2+Real.pi/40) =
        Real.pi/20 + (j+k+1:ℕ)*(2*Real.pi)+Real.pi by push_cast; ring,
    Real.sin_add_pi, Real.sin_add_nat_mul_two_pi]

def cotB (L : ℕ) (u : ℝ) : ℝ := 4/(pHi*u)-pHi*u/(8*(L:ℝ)^2)

/-- General negative-mode grid bound. Positive weights multiply a
    rigorous upper bound on the negative cosine sum. -/
theorem neg_grid (L : ℕ) (u b : ℝ) (hL : 1000000 ≤ L)
    (hu : 0 < u) (hu' : u < 2400) (hb : 0 ≤ b)
    (hs : Real.sin (Real.pi*u/2) ≤ -b) :
    (∑ i ∈ range (2*L), C L (Real.pi*u/(2*L)) i) ≤
      -(L:ℝ)*b*cotB L u := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hl' : (1000000:ℝ) ≤ L := by exact_mod_cast hL
  let x : ℝ := Real.pi*u/(4*L)
  have hx : 0<x := by unfold x; positivity
  have hx1 : x<1 := by
    dsimp [x]
    rw [div_lt_iff₀ (by positivity)]
    have hp : Real.pi < 4 := by linarith [pi_hi, (show pHi<4 by norm_num [pHi])]
    nlinarith [mul_lt_mul_of_pos_right hp hu]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsum := grid_sum L (Real.pi*u/(2*L))
  have hhalf : Real.pi*u/(2*L)/2=x := by dsimp [x]; ring
  have hscale : Real.pi*u/(2*L)*L=Real.pi*u/2 := by field_simp; ring
  rw [hhalf,hscale] at hsum
  have heq : (∑ i ∈ range (2*L), C L (Real.pi*u/(2*L)) i) =
      Real.sin (Real.pi*u/2)*(Real.cos x/Real.sin x) := by
    rw [← mul_div_assoc, eq_div_iff (ne_of_gt hsin)]
    linarith
  have hcot := cot_lower x hx hx1
  have h1 : (L:ℝ)*(4/(pHi*u)) ≤ 1/x := by
    rw [show 1/x = (L:ℝ)*(4/(Real.pi*u)) by dsimp [x]; field_simp; ring]
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right pi_hi hu.le)
  have h2 : x/2 ≤ (L:ℝ)*(pHi*u/(8*(L:ℝ)^2)) := by
    rw [show x/2=Real.pi*u/(8*L) by dsimp [x]; ring,
      show (L:ℝ)*(pHi*u/(8*(L:ℝ)^2))=pHi*u/(8*L) by field_simp; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right pi_hi hu.le) (by positivity)
  have hB : (L:ℝ)*cotB L u ≤ Real.cos x/Real.sin x := by
    unfold cotB
    rw [mul_sub]
    linarith
  rw [heq]
  calc _ ≤ -b*(Real.cos x/Real.sin x) :=
        mul_le_mul_of_nonneg_right hs (div_nonneg hcos hsin.le)
    _ ≤ -b*((L:ℝ)*cotB L u) := mul_le_mul_of_nonpos_left hB (by linarith)
    _ = _ := by ring

theorem shifted_mean (L j : ℕ) (hL : 1000000 ≤ L) (hj : j<300) :
    dot L one (C L (shiftFreq L j)) ≤ -(L:ℝ)*cosLo*cotB L (r j) := by
  have hl : 0<L := by omega
  have hs := shift_sin L j hl
  have hs' : Real.sin (Real.pi*r j/2) ≤ -cosLo := by
    rw [← show shiftFreq L j*L = Real.pi*r j/2 by
      unfold shiftFreq; field_simp; ring, hs]
    linarith [coslo_le]
  simpa [dot, one, shiftFreq] using
    neg_grid L (r j) cosLo hL (r_pos j) (by linarith [r_lt j hj]) cosLo_mem.1 hs'

theorem shifted_gram (L j k : ℕ) (hL : 1000000 ≤ L)
    (hj : j<300) (hk : k<300) :
    dot L (C L (shiftFreq L j)) (C L (shiftFreq L k)) ≤
      (L:ℝ)*((if j=k then 1 else 0)-sinLo/2*cotB L (r j+r k)) := by
  have hl : 0<L := by omega
  have hlr : (0:ℝ)<L := by exact_mod_cast hl
  have ha : 0 < shiftFreq L j := by unfold shiftFreq; positivity [r_pos j]
  have hb : 0 < shiftFreq L k := by unfold shiftFreq; positivity [r_pos k]
  have hfr (i:ℕ) (hi:i<300) : shiftFreq L i < Real.pi := by
    unfold shiftFreq
    rw [div_lt_iff₀ (by positivity)]
    have hL' : (1000000:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_pos Real.pi_pos (show 0<2*(L:ℝ)-r i by linarith [r_lt i hi])]
  have hp : (∑ i ∈ range (2*L), C L (shiftFreq L j+shiftFreq L k) i) ≤
      -(L:ℝ)*sinLo*cotB L (r j+r k) := by
    have hs : Real.sin (Real.pi*(r j+r k)/2) ≤ -sinLo := by
      rw [← show (shiftFreq L j+shiftFreq L k)*L=Real.pi*(r j+r k)/2 by
        unfold shiftFreq; field_simp; ring, shift_pair_sin L j k hl]
      linarith [sinlo_le]
    have h := neg_grid L (r j+r k) sinLo hL (by positivity [r_pos j,r_pos k])
      (by linarith [r_lt j hj,r_lt k hk]) sinLo_mem.1 hs
    rw [show Real.pi*(r j+r k)/(2*L)=shiftFreq L j+shiftFreq L k by
      unfold shiftFreq; ring] at h
    exact h
  have hprod : 2*dot L (C L (shiftFreq L j)) (C L (shiftFreq L k)) =
      (∑ i ∈ range (2*L), C L (shiftFreq L j+shiftFreq L k) i)+
      ∑ i ∈ range (2*L), C L (shiftFreq L j-shiftFreq L k) i := by
    unfold dot
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    unfold C
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  by_cases he:j=k
  · subst k
    have hzero : (∑ i ∈ range (2*L), C L (shiftFreq L j-shiftFreq L j) i) =
        2*(L:ℝ) := by simp [C]
    rw [hzero] at hprod
    simp
    linarith
  · have hs : Real.sin ((shiftFreq L j-shiftFreq L k)*L)=0 := by
      rw [sub_mul,shift_mul L j hl,shift_mul L k hl,
        show (2*(j:ℝ)+1)*Real.pi+Real.pi/2+Real.pi/40-
          ((2*(k:ℝ)+1)*Real.pi+Real.pi/2+Real.pi/40)=
            ((2*(j:ℤ)-2*k:ℤ):ℝ)*Real.pi by push_cast; ring, Real.sin_int_mul_pi]
    have hne : shiftFreq L j ≠ shiftFreq L k := by
      intro h
      have hh := congrArg (fun x:ℝ => x*L) h
      rw [shift_mul L j hl,shift_mul L k hl] at hh
      have hcast : (j:ℝ) ≠ k := by exact_mod_cast he
      apply hcast
      have hz : ((j:ℝ)-k)*Real.pi=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right Real.pi_ne_zero)
    have hsn : Real.sin ((shiftFreq L j-shiftFreq L k)/2) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · rw [show (shiftFreq L j-shiftFreq L k)/2= -((shiftFreq L k-shiftFreq L j)/2) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (sine_half_ne (by linarith) (by linarith [hfr k hk]))
      · exact sine_half_ne (by linarith) (by linarith [hfr j hj])
    rw [grid_zero L _ hs hsn, add_zero] at hprod
    simp [he]
    linarith

end
end White241Cosine
