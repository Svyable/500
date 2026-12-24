import Moments
import Supply

open Filter Erdos851 Erdos851.ShiftSieve
open scoped Classical Topology
namespace Escape

/-- The missing upper bound on the mean of the rough majorant. -/
private theorem cap {S z : ℕ} (hs : 0 < S) (hz : 2 ≤ z) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ J : ℕ in atTop,
      J * localEulerProduct oneShiftDensity z (roughCutoff S J) ≤ B := by
  obtain ⟨c,hc,lower⟩ := weak_mertens_third_lower_all
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have zp : 0 < partial_euler_product z :=
    lt_of_lt_of_le (by norm_num) partial_euler_trivial_lower_bound
  let D := 8*S
  have hd : 0 < D := by unfold D; omega
  refine ⟨2 * D * partial_euler_product z / (c * Real.log 2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop D,(tendsto_roughCutoff_atTop S hs).eventually
    (eventually_ge_atTop z)] with J hj hy
  let y := roughCutoff S J
  have yl : 1 ≤ y := le_trans (by decide : 1 ≤ 2) (hz.trans hy)
  have yr : 1 ≤ (y:ℝ) := by exact_mod_cast yl
  have lb : c * Real.log y ≤ partial_euler_product y := by
    simpa [Real.norm_of_nonneg (Real.log_nonneg yr),
      Real.norm_of_nonneg (zero_le_one.trans
        (partial_euler_trivial_lower_bound (n := y)))] using lower y yr
  have eq : Real.log (y:ℝ) = ((J/D:ℕ):ℝ)*Real.log 2 := by
    unfold y roughCutoff D
    push_cast
    rw [Real.log_pow]
  rw [eq] at lb
  have hdv : (J:ℝ) ≤ 2*(D:ℝ)*((J/D:ℕ):ℝ) := by
    have hx := Nat.div_add_mod J D
    have hu := Nat.mod_lt J hd
    have ho : 1 ≤ J/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
    have hx' := Nat.mul_le_mul_left D ho
    exact_mod_cast (show J ≤ 2*D*(J/D) by nlinarith)
  let V := localEulerProduct oneShiftDensity z y
  have hv : 0 < V := oneShift_localEulerProduct_pos
  have prod : partial_euler_product y * V = partial_euler_product z := by
    have hinv := oneShift_inverseLocalEulerProduct_eq hy
    rw [inverseLocalEulerProduct_eq_inv] at hinv
    have h' : V⁻¹ * partial_euler_product z = partial_euler_product y :=
      (eq_div_iff zp.ne').mp hinv
    rw [← h']
    field_simp
  have mid := mul_le_mul_of_nonneg_right lb hv.le
  rw [prod] at mid
  apply (le_div_iff₀ (by positivity)).mpr
  change (J:ℝ) * V * (c * Real.log 2) ≤ _
  exact (show (J:ℝ) * V * (c * Real.log 2) ≤
      2 * D * (c * (((J/D:ℕ):ℝ)*Real.log 2) * V) from by
        linarith only [mul_le_mul_of_nonneg_right hdv (show 0 ≤ V * (c * Real.log 2) by positivity)]).trans
    (mul_le_mul_of_nonneg_left mid (by positivity))

private theorem domination {S z X : ℕ} (hx : 0 < X) (n : ℕ) :
    (powers X n).card ≤ roughCount z (roughCutoff S (logIndex X)+1) (logIndex X) n := by
  have le : roughCutoff S (logIndex X) ≤ X :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self (logIndex X) (8*S))).trans
      (pow_logIndex_le hx)
  unfold roughCount
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hki,hgt,hp⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hki,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro dv
  obtain ⟨q,hq,hq'⟩ := (hp.prime.dvd_finsetProd_iff id).mp dv
  obtain ⟨hq1,hq2⟩ := Finset.mem_filter.mp hq
  have hi := (Finset.mem_Ioo.mp hq1).2
  have hlo : n-2^k ≤ q := Nat.le_of_dvd hq2.pos hq'
  omega

theorem energy : Energy := by
  obtain ⟨S,z,hs,hz,hm⟩ := chooseSecond
  obtain ⟨B,hb,hcap⟩ := cap hs hz
  refine ⟨2*B^2+B,by positivity,?_⟩
  filter_upwards [hm,tendsto_logIndex_atTop.eventually hcap,eventually_gt_atTop 0]
    with X h hle hx
  let J := logIndex X
  let y := roughCutoff S J
  let u := (J:ℝ) * localEulerProduct oneShiftDensity z y
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) oneShift_localEulerProduct_pos.le
  have hi : u ≤ B := hle
  calc
    _ ≤ ∑ n ∈ dyadicInterval X, (roughCount z (y+1) J n : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro n _
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast domination (S := S) (z := z) hx n) _
    _ ≤ 2*u^2*X + u*X := h
    _ ≤ _ := by rw [add_mul]; gcongr

/-- A prime `n - 2^k` above `X` has no prime factor below the rough cutoff. -/
private theorem rough {S z X n k : ℕ} (hx : 0 < X) (hk : k ∈ powers X n) :
    Nat.Coprime (n - 2^k) (mediumPrimeProduct z (roughCutoff S (logIndex X)+1)) := by
  have le : roughCutoff S (logIndex X) ≤ X :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self (logIndex X) (8*S))).trans
      (pow_logIndex_le hx)
  obtain ⟨_,hgt,hp⟩ := Finset.mem_filter.mp hk
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro dv
  obtain ⟨q,hq,hq'⟩ := (hp.prime.dvd_finsetProd_iff id).mp dv
  obtain ⟨hq1,hq2⟩ := Finset.mem_filter.mp hq
  have hi := (Finset.mem_Ioo.mp hq1).2
  have hlo : n-2^k ≤ q := Nat.le_of_dvd hq2.pos hq'
  omega

/-- The row form of the second moment: each exponent `k` carries a
`1/log X` share, uniformly in `k`. -/
theorem rowEnergy : RowEnergy := by
  obtain ⟨S,z,hs,hz,hm⟩ := chooseRow
  obtain ⟨B,hb,hcap⟩ := cap hs hz
  refine ⟨2*B^2+2*B+2,by positivity,?_⟩
  filter_upwards [hm,tendsto_logIndex_atTop.eventually hcap,eventually_gt_atTop 0]
    with X h hle hx
  intro k hk
  have hkJ : k ∈ powIndices (logIndex X) := Finset.mem_range.mpr hk
  have key : (∑ n ∈ (Finset.Ioc X (2*X)).filter (fun n => k ∈ powers X n),
      (powers X n).card) ≤
      ∑ l ∈ powIndices (logIndex X),
        (siftedShiftCandidates {2^k, 2^l} X z (roughCutoff S (logIndex X)+1)).card := by
    rw [← sum_rough_mul_roughCount, dyadicInterval, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n _
    by_cases h1 : k ∈ powers X n
    · rw [if_pos h1, if_pos (rough (S := S) (z := z) hx h1)]
      exact domination hx n
    · rw [if_neg h1]
      exact Nat.zero_le _
  have key' : (∑ n ∈ (Finset.Ioc X (2*X)).filter (fun n => k ∈ powers X n),
      ((powers X n).card : ℝ)) ≤
      ∑ l ∈ powIndices (logIndex X),
        ((siftedShiftCandidates {2^k, 2^l} X z (roughCutoff S (logIndex X)+1)).card : ℝ) := by
    exact_mod_cast key
  have hu : 0 ≤ (logIndex X : ℝ) * localEulerProduct oneShiftDensity z
      (roughCutoff S (logIndex X)) :=
    mul_nonneg (Nat.cast_nonneg _) oneShift_localEulerProduct_pos.le
  have hi : (logIndex X : ℝ) * localEulerProduct oneShiftDensity z
      (roughCutoff S (logIndex X)) ≤ B := hle
  have h2 := pow_le_pow_left₀ hu hi 2
  calc
    _ ≤ (Nat.log 2 X : ℝ) * ∑ l ∈ powIndices (logIndex X),
        ((siftedShiftCandidates {2^k, 2^l} X z (roughCutoff S (logIndex X)+1)).card : ℝ) :=
      mul_le_mul_of_nonneg_left key' (Nat.cast_nonneg _)
    _ ≤ _ := h k hkJ
    _ ≤ (2*B^2+2*B+2) * X := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith

theorem supply : Supply := supply_of_pnt Erdos387.PNT_fixed_modulus

end Escape
