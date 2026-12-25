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
theorem pi_hi : Real.pi ≤ pHi := by unfold pHi; linarith [Real.pi_lt_d6]
theorem pi_lo : pLo ≤ Real.pi := by unfold pLo; linarith [Real.pi_gt_d6]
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
  have hscale : Real.pi*u/(2*L)*L=Real.pi*u/2 := by field_simp
  rw [hhalf,hscale] at hsum
  have heq : (∑ i ∈ range (2*L), C L (Real.pi*u/(2*L)) i) =
      Real.sin (Real.pi*u/2)*(Real.cos x/Real.sin x) := by
    rw [← mul_div_assoc, eq_div_iff (ne_of_gt hsin)]
    linarith
  have hcot := cot_lower x hx hx1
  have h1 : (L:ℝ)*(4/(pHi*u)) ≤ 1/x := by
    rw [show 1/x = (L:ℝ)*(4/(Real.pi*u)) by dsimp [x]; field_simp]
    apply mul_le_mul_of_nonneg_left _ hl.le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right pi_hi hu.le)
  have h2 : x/2 ≤ (L:ℝ)*(pHi*u/(8*(L:ℝ)^2)) := by
    rw [show x/2=Real.pi*u/(8*L) by dsimp [x]; ring,
      show (L:ℝ)*(pHi*u/(8*(L:ℝ)^2))=pHi*u/(8*L) by field_simp]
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
      unfold shiftFreq; field_simp, hs]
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
        unfold shiftFreq; field_simp, shift_pair_sin L j k hl]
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

def S1 : ℝ := ∑ j ∈ range 300, 1/(r j)^2
def S2 : ℝ := ∑ j ∈ range 300, ∑ k ∈ range 300, 1/(r j*r k*(r j+r k))

def i1 (j : ℕ) : ℕ := 400*10^12/(80*j+61)^2
def i2 (j k : ℕ) : ℕ := 8000*10^12/((80*j+61)*(80*k+61)*(80*(j+k)+122))

theorem i1_le (j : ℕ) : (i1 j:ℝ) ≤ (10:ℝ)^12*(1/(r j)^2) := by
  have h := (Nat.cast_div_le (α:=ℝ) (m:=400*10^12) (n:=(80*j+61)^2))
  change (i1 j:ℝ) ≤ _ at h
  convert h using 1
  push_cast
  unfold r
  field_simp
  ring

theorem i2_le (j k : ℕ) : (i2 j k:ℝ) ≤ (10:ℝ)^12*(1/(r j*r k*(r j+r k))) := by
  have h := (Nat.cast_div_le (α:=ℝ) (m:=8000*10^12)
    (n:=(80*j+61)*(80*k+61)*(80*(j+k)+122)))
  change (i2 j k:ℝ) ≤ _ at h
  convert h using 1
  push_cast
  unfold r
  field_simp
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem i1_total : (∑ j ∈ range 300, i1 j) = 154611095997 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem i2_total : (∑ j ∈ range 300, ∑ k ∈ range 300, i2 j k) = 58170045758 := by decide +kernel

theorem S1_lower : (154611095997/10^12:ℝ) ≤ S1 := by
  have h := sum_le_sum (s:=range 300) (fun j _ => i1_le j)
  rw [← Nat.cast_sum, i1_total, ← mul_sum] at h
  unfold S1
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem S2_lower : (58170045758/10^12:ℝ) ≤ S2 := by
  have h := sum_le_sum (s:=range 300) (fun j _ =>
    sum_le_sum (s:=range 300) (fun k _ => i2_le j k))
  simp_rw [← Nat.cast_sum, ← mul_sum] at h
  rw [i2_total] at h
  unfold S2
  rw [div_le_iff₀ (by norm_num)]
  linarith

/- Terms of the orthogonality correction grouped into two exact
   reciprocal ledgers, with the finite-height error retained explicitly. -/
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem he1 (L:ℕ) (hl:0<(L:ℝ)) : ∑ j ∈ range 300, shiftW j*(-(L:ℝ)*cosLo*cotB L (r j)) =
    -(L:ℝ)*(4*cosLo*K/pHi)*S1+(L:ℝ)*(cosLo*K*pHi/(8*(L:ℝ)^2))*300 := by
  unfold S1
  have hterm (j:ℕ) : shiftW j*(-(L:ℝ)*cosLo*cotB L (r j)) =
      -(L:ℝ)*(4*cosLo*K/pHi)*(1/(r j)^2)+(L:ℝ)*(cosLo*K*pHi/(8*(L:ℝ)^2)) := by
    unfold shiftW cotB
    field_simp [ne_of_gt (r_pos j), ne_of_gt pHi_pos, ne_of_gt hl]
    ring
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  simp only [Nat.cast_ofNat]
  ring

theorem hdiag (L:ℕ) : ∑ j ∈ range 300, ∑ k ∈ range 300,
    shiftW j*shiftW k*((L:ℝ)*(if j=k then 1 else 0)) = (L:ℝ)*K^2*S1 := by
  have hterm (j:ℕ) (hj:j∈range 300) :
      (∑ k ∈ range 300, shiftW j*shiftW k*((L:ℝ)*(if j=k then 1 else 0))) =
        (L:ℝ)*K^2*(1/(r j)^2) := by
    simp_rw [mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq,ite_eq_left hj]
    unfold shiftW
    ring
  rw [sum_congr rfl fun j hj => hterm j hj, ← mul_sum]
  rfl

theorem htail : (∑ j ∈ range 300, ∑ k ∈ range 300, (1/r j+1/r k)) ≤ (2:ℝ)*300^2/3 := by
  have hper (j k:ℕ) : 1/r j+1/r k ≤ (2:ℝ)/3 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) (r_ge j)
    have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) (r_ge k)
    linarith
  calc _ ≤ ∑ j ∈ range 300, ∑ k ∈ range 300, (2:ℝ)/3 :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => hper j k
  _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; norm_num

theorem hnegterm (L:ℕ) (hl:0<(L:ℝ)) (j k:ℕ) :
    - (shiftW j*shiftW k*((L:ℝ)*(sinLo/2*cotB L (r j+r k)))) =
    -(L:ℝ)*(2*sinLo*K^2/pHi)*(1/(r j*r k*(r j+r k))) +
      (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*(1/r j+1/r k) := by
  unfold shiftW cotB
  field_simp [ne_of_gt (r_pos j), ne_of_gt (r_pos k), ne_of_gt pHi_pos,
    ne_of_gt hl, ne_of_gt (add_pos (r_pos j) (r_pos k))]
  ring

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem hgram (L:ℕ) (hl:0<(L:ℝ)) : (∑ j ∈ range 300, ∑ k ∈ range 300,
      shiftW j*shiftW k*((L:ℝ)*((if j=k then 1 else 0)-sinLo/2*cotB L (r j+r k)))) =
    (L:ℝ)*K^2*S1-(L:ℝ)*(2*sinLo*K^2/pHi)*S2+
    (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*
      (∑ j ∈ range 300, ∑ k ∈ range 300, (1/r j+1/r k)) := by
  have hterm (j k:ℕ) :
      shiftW j*shiftW k*((L:ℝ)*((if j=k then 1 else 0)-sinLo/2*cotB L (r j+r k))) =
      shiftW j*shiftW k*((L:ℝ)*(if j=k then 1 else 0)) +
      (-(L:ℝ)*(2*sinLo*K^2/pHi)*(1/(r j*r k*(r j+r k))) +
      (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*(1/r j+1/r k)) := by
    rw [← hnegterm L hl]
    ring
  have hexpand :
      (∑ j ∈ range 300, ∑ k ∈ range 300,
        shiftW j*shiftW k*((L:ℝ)*((if j=k then 1 else 0)-sinLo/2*cotB L (r j+r k)))) =
      (∑ j ∈ range 300, ∑ k ∈ range 300, shiftW j*shiftW k*((L:ℝ)*(if j=k then 1 else 0))) +
      ((∑ j ∈ range 300, ∑ k ∈ range 300,
        -(L:ℝ)*(2*sinLo*K^2/pHi)*(1/(r j*r k*(r j+r k)))) +
      (∑ j ∈ range 300, ∑ k ∈ range 300,
        (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*(1/r j+1/r k))) := by
    rw [sum_congr rfl fun j _ => sum_congr rfl fun k _ => hterm j k]
    simp only [sum_add_distrib]
  rw [hexpand, hdiag L]
  have hnegative : (∑ j ∈ range 300, ∑ k ∈ range 300,
      -(L:ℝ)*(2*sinLo*K^2/pHi)*(1/(r j*r k*(r j+r k)))) =
        -(L:ℝ)*(2*sinLo*K^2/pHi)*S2 := by
    unfold S2
    simp only [mul_sum]
  have hpositive : (∑ j ∈ range 300, ∑ k ∈ range 300,
      (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*(1/r j+1/r k)) =
        (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*
          (∑ j ∈ range 300, ∑ k ∈ range 300, (1/r j+1/r k)) := by
    simp only [mul_sum]
  rw [hnegative,hpositive]
  ring

theorem shifted_scalar_certificate (L s1 s2:ℝ) (hl:0<L) (hl2:10^12≤L^2)
    (hs1lo : (154611095997/10^12:ℝ) ≤ s1)
    (hs2lo : (58170045758/10^12:ℝ) ≤ s2) :
    2+(K^2-8*cosLo*K/pHi)*s1-(2*sinLo*K^2/pHi)*s2+
        cosLo*K*pHi*300/(4*L^2)+sinLo*K^2*pHi*300^2/(24*L^2) ≤
        1/(5743/10000:ℝ) := by
  have hc1 : K^2-8*cosLo*K/pHi ≤ 0 := by norm_num [K,cosLo,pHi]
  have hc2 : 0 ≤ 2*sinLo*K^2/pHi := by norm_num [K,sinLo,pHi,pLo]
  have hs1 := mul_le_mul_of_nonpos_left hs1lo hc1
  have hs2 := mul_le_mul_of_nonneg_left hs2lo hc2
  have hE1 : cosLo*K*pHi*300/(4*(L:ℝ)^2) ≤ K*pHi*300/(4*10^12) := by
    calc
      _ ≤ K*pHi*300/(4*(L:ℝ)^2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := mul_le_mul_of_nonneg_right cosLo_mem.2 (show 0≤K*pHi*300 by norm_num [K,pHi])
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num [K,pHi]) (by norm_num) (by nlinarith)
  have hE2 : sinLo*K^2*pHi*300^2/(24*(L:ℝ)^2) ≤
      K^2*pHi*300^2/(24*10^12) := by
    calc
      _ ≤ K^2*pHi*300^2/(24*(L:ℝ)^2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := mul_le_mul_of_nonneg_right sinLo_mem.2
          (show 0≤K^2*pHi*300^2 by norm_num [K,pHi])
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num [K,pHi]) (by norm_num) (by nlinarith)
  have hcert : 2+(K^2-8*cosLo*K/pHi)*(154611095997/10^12)-
      (2*sinLo*K^2/pHi)*(58170045758/10^12)+K*pHi*300/(4*10^12)+
      K^2*pHi*300^2/(24*10^12) ≤ 1/(5743/10000:ℝ) := by
    norm_num [K,cosLo,sinLo,pHi,pLo]
  have hfinal : 2+(K^2-8*cosLo*K/pHi)*s1-(2*sinLo*K^2/pHi)*s2+
        cosLo*K*pHi*300/(4*(L:ℝ)^2)+sinLo*K^2*pHi*300^2/(24*(L:ℝ)^2) ≤
        1/(5743/10000:ℝ) := by linarith
  exact hfinal

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
theorem shifted_norm_upper (L : ℕ) (hL : 1000000 ≤ L) :
    dot L (testModes L 300 shiftW (shiftFreq L)) (testModes L 300 shiftW (shiftFreq L)) ≤
      (L:ℝ)/(5743/10000) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hl' : (1000000:ℝ) ≤ L := by exact_mod_cast hL
  have hl2 : (10^12:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  have hm1 : (∑ j ∈ range 300, shiftW j*dot L one (C L (shiftFreq L j))) ≤
      ∑ j ∈ range 300, shiftW j*(-(L:ℝ)*cosLo*cotB L (r j)) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (shifted_mean L j hL (mem_range.1 hj)) (shiftW_nonneg j)
  have hm2 : (∑ j ∈ range 300, ∑ k ∈ range 300,
      shiftW j*shiftW k*dot L (C L (shiftFreq L j)) (C L (shiftFreq L k))) ≤
      ∑ j ∈ range 300, ∑ k ∈ range 300,
        shiftW j*shiftW k*((L:ℝ)*((if j=k then 1 else 0)-sinLo/2*cotB L (r j+r k))) :=
    sum_le_sum fun j hj => sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (shifted_gram L j k hL (mem_range.1 hj) (mem_range.1 hk))
        (mul_nonneg (shiftW_nonneg j) (shiftW_nonneg k))
  -- The mean and Gram upper sides are now grouped into reciprocal ledgers.
  rw [he1 L hl] at hm1
  rw [hgram L hl] at hm2
  have htail' := mul_le_mul_of_nonneg_left htail
    (show 0 ≤ (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2)) by positivity [sinLo_mem.1,pHi_pos])
  have hcombined : dot L (testModes L 300 shiftW (shiftFreq L))
      (testModes L 300 shiftW (shiftFreq L)) ≤
      (L:ℝ)*(2+(K^2-8*cosLo*K/pHi)*S1-(2*sinLo*K^2/pHi)*S2+
        cosLo*K*pHi*300/(4*(L:ℝ)^2)+sinLo*K^2*pHi*300^2/(24*(L:ℝ)^2)) := by
    rw [modes_norm]
    calc
      _ ≤ 2*(L:ℝ) + 2*(-(L:ℝ)*(4*cosLo*K/pHi)*S1+
          (L:ℝ)*(cosLo*K*pHi/(8*(L:ℝ)^2))*300) +
          ((L:ℝ)*K^2*S1-(L:ℝ)*(2*sinLo*K^2/pHi)*S2+
          (L:ℝ)*(sinLo*K^2*pHi/(16*(L:ℝ)^2))*(2*300^2/3)) := by linarith [hm1,hm2,htail']
      _ = _ := by field_simp [ne_of_gt hl, ne_of_gt pHi_pos]; ring
  have hfinal := shifted_scalar_certificate (L:ℝ) S1 S2 hl hl2 S1_lower S2_lower
  calc _ ≤ _ := hcombined
    _ ≤ (L:ℝ)*(1/(5743/10000:ℝ)) := mul_le_mul_of_nonneg_left hfinal hl.le
    _ = _ := by ring

open White241Transfer Erdos241Counting

theorem shifted_energy {ι:Type*} {P:Finset ι} {σ:ι→ℕ} {L:ℕ}
    (hL : 1000000 ≤ L) (hσ : ∀ p∈P, σ p+1≤L) :
    (5743/10000:ℝ)*(P.card:ℝ)^4 ≤ (L:ℝ)*quadEnergy P σ := by
  have h := projectionModes L 300 shiftW (shiftFreq L) (diffCnt P σ L)
    (5743/10000) ((P.card:ℝ)^2) (by norm_num) (by positivity)
    (fun j _ => shiftW_nonneg j) (diff_mass hσ)
    (fun j _ => diff_positive hσ _) (shifted_norm_upper L hL)
  rw [diff_energy hσ] at h
  convert h using 1; ring

theorem shifted_transfer {N u : ℕ} {A : Finset ℕ} (hN : 1000000 ≤ N)
    (hA : A ⊆ Icc 1 N) (hB : IsBr 3 A) (hu : 1 ≤ u) (hm : A.Nonempty) :
    (5743/10000:ℝ)*(A.card:ℝ)^3*u ≤ 2*((N:ℝ)+u+1)*(u+nearPairs A u) := by
  apply transfer_bound_of_quad_lower hB hu hm
  have hσ : ∀ p∈cells A u, pos p+1≤N+u+1 := by
    intro p hp
    simp only [cells, mem_product, mem_range] at hp
    have := (mem_Icc.1 (hA hp.1)).2
    simp only [pos]; omega
  have h := shifted_energy (show 1000000 ≤ N+u+1 by omega) hσ
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem greenWhiteInput_shifted : GreenWhiteInput (5743/10000) :=
  greenWhiteInput_of_eventually (by norm_num) fun _ hδ hδ1 =>
    eventually_cube_of_transfer_at 1000000 (@shifted_transfer) hδ hδ1

theorem shifted_coefficient_lt_cosine :
    (2/(5743/10000):ℝ)^((1:ℝ)/3) < (2/(573/1000):ℝ)^((1:ℝ)/3) :=
  Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)

end
end White241Cosine

#print axioms White241Cosine.neg_grid
#print axioms White241Cosine.shifted_mean
#print axioms White241Cosine.shifted_gram
#print axioms White241Cosine.S1_lower
#print axioms White241Cosine.S2_lower
#print axioms White241Cosine.shifted_norm_upper
#print axioms White241Cosine.shifted_energy
#print axioms White241Cosine.shifted_transfer
#print axioms White241Cosine.greenWhiteInput_shifted
#print axioms White241Cosine.shifted_coefficient_lt_cosine
