import ErdosProblems.Erdos851.UniformBetaEstimates

/-!
# One row of the #851 second moment

The #851 sieve bounds the full second moment of the rough representation
count. Here one exponent `k` is fixed: summing the two-shift counts over
the partner exponent costs a factor `J` less, because Romanoff's average
of the singular factor over the gaps `|k - l|` is bounded (Romanoff;
Erdős–Turán). This is the classical second-moment estimate, restricted
to one row.
-/

open scoped BigOperators

namespace Erdos851

open ShiftSieve

/-- The singular factor of a difference of two powers of two depends only
on the gap, because every sieving prime is odd. -/
theorem singularFactor_powGap (z y a b : ℕ) (hz : 2 ≤ z) (hab : a ≤ b) :
    singularFactor (Nat.dist (2 ^ a) (2 ^ b)) z y =
      ∑ q ∈ singularPrimeProducts z y with q ∣ 2 ^ (0 + (b - a)) - 2 ^ 0,
        romanoffCoeff q := by
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  rw [Nat.dist_eq_sub_of_le hpow, singularFactor_eq_sum_romanoffCoeff _ z y hz]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [Finset.mem_filter]
  refine and_congr_right fun hq => ?_
  have hodd := odd_of_mem_singularPrimeProducts hz hq
  have e : 2 ^ b = 2 ^ (a + (b - a)) := by rw [Nat.add_sub_of_le hab]
  rw [e, dvd_two_pow_add_sub_two_pow_iff_twoOrder_dvd hodd,
    dvd_two_pow_add_sub_two_pow_iff_twoOrder_dvd hodd]

/-- Romanoff's average along one row: the singular factors of `2^k - 2^l`
over all partners `l ≠ k` sum to at most `J (1 + tail)`. -/
theorem rowSingular (z y J k : ℕ) (hz : 2 ≤ z) (hk : k ∈ powIndices J) :
    ∑ l ∈ (powIndices J).erase k, singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y ≤
      (J : ℝ) * (1 + romanoffTail z) := by
  let Q := singularPrimeProducts z y
  let G : ℕ → ℝ := fun h =>
    ∑ q ∈ Q with q ∣ 2 ^ (0 + h) - 2 ^ 0, romanoffCoeff q
  let R : ℝ := ∑ q ∈ Q, romanoffTerm q
  have hQodd : ∀ q ∈ Q, Odd q := fun q hq => odd_of_mem_singularPrimeProducts hz hq
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun q _ => romanoffTerm_nonneg q
  have hRtail : R ≤ 1 + romanoffTail z := by
    apply sum_romanoffTerm_le_one_add_tail Q z
    intro q hq
    by_cases hq1 : q = 1
    · exact Or.inl hq1
    · exact Or.inr (z_lt_of_mem_singularPrimeProducts_of_ne_one hq hq1)
  have hkJ : k < J := Finset.mem_range.mp hk
  have hlow : (∑ l ∈ (powIndices J).erase k with l < k,
      singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) =
      ∑ h ∈ Finset.Ioc 0 k, G h := by
    apply Finset.sum_bij (fun l _ => k - l)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      simp only [Finset.mem_Ioc]
      omega
    · intro l₁ hl₁ l₂ hl₂ he
      simp only [Finset.mem_filter, Finset.mem_erase] at hl₁ hl₂
      omega
    · intro h hh
      simp only [Finset.mem_Ioc] at hh
      refine ⟨k - h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, powIndices, Finset.mem_range]
        omega
      · omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      rw [Nat.dist_comm]
      exact singularFactor_powGap z y l k hz hl.2.le
  have hupp : (∑ l ∈ (powIndices J).erase k with ¬ l < k,
      singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) =
      ∑ h ∈ Finset.Ioc 0 (J - 1 - k), G h := by
    apply Finset.sum_bij (fun l _ => l - k)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase, powIndices,
        Finset.mem_range] at hl
      simp only [Finset.mem_Ioc]
      omega
    · intro l₁ hl₁ l₂ hl₂ he
      simp only [Finset.mem_filter, Finset.mem_erase] at hl₁ hl₂
      omega
    · intro h hh
      simp only [Finset.mem_Ioc] at hh
      refine ⟨k + h, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_erase, powIndices, Finset.mem_range]
        omega
      · omega
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase] at hl
      exact singularFactor_powGap z y k l hz (by omega)
  have h1 : ∑ h ∈ Finset.Ioc 0 k, G h ≤ (k : ℝ) * R :=
    average_powDifference_singularSum_le Q hQodd 0 k
  have h2 : ∑ h ∈ Finset.Ioc 0 (J - 1 - k), G h ≤ ((J - 1 - k : ℕ) : ℝ) * R :=
    average_powDifference_singularSum_le Q hQodd 0 (J - 1 - k)
  have hc : (k : ℝ) + ((J - 1 - k : ℕ) : ℝ) ≤ J := by
    exact_mod_cast (show k + (J - 1 - k) ≤ J by omega)
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have p1 := mul_le_mul_of_nonneg_right hc hR0
  have p2 := mul_le_mul_of_nonneg_left hRtail hJ
  calc
    ∑ l ∈ (powIndices J).erase k, singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y =
        (∑ l ∈ (powIndices J).erase k with l < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) +
        ∑ l ∈ (powIndices J).erase k with ¬ l < k,
          singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = (∑ h ∈ Finset.Ioc 0 k, G h) + ∑ h ∈ Finset.Ioc 0 (J - 1 - k), G h := by
      rw [hlow, hupp]
    _ ≤ (J : ℝ) * (1 + romanoffTail z) := by linarith

/-- Fixing one rough exponent, the remaining rough count is a row of
two-shift sieve counts. -/
theorem sum_rough_mul_roughCount (z Y J X k : ℕ) :
    ∑ a ∈ dyadicInterval X,
        (if Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y) then
          roughCount z Y J a else 0) =
      ∑ l ∈ powIndices J, (siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card := by
  classical
  have hexp : ∀ a, (if Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y) then
      roughCount z Y J a else 0) =
      ∑ l ∈ powIndices J, if Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y) ∧
            Nat.Coprime (a - 2 ^ l) (mediumPrimeProduct z Y) then 1 else 0 := by
    intro a
    rw [roughCount, Finset.card_eq_sum_ones, Finset.sum_filter]
    by_cases h : Nat.Coprime (a - 2 ^ k) (mediumPrimeProduct z Y)
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : Nat.Coprime (a - 2 ^ l) (mediumPrimeProduct z Y)
      · rw [if_pos hl, if_pos ⟨h, hl⟩]
      · rw [if_neg hl, if_neg (fun hh => hl hh.2)]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (fun hh => h hh.1)]
  rw [Finset.sum_congr rfl (fun a _ => hexp a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [siftedShiftCandidates, dyadicInterval]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mediumPrimeProduct_eq_sievePrimeProduct]
  by_cases hkl : 2 ^ k = 2 ^ l
  · simp [shiftedProduct, hkl, Nat.coprime_comm]
  · have hprod : shiftedProduct {2 ^ k, 2 ^ l} a =
        (a - 2 ^ k) * (a - 2 ^ l) := by
      simp [shiftedProduct, hkl]
    rw [hprod]
    simp only [Nat.coprime_mul_iff_right]
    simp [Nat.coprime_comm]

/-- Row bound from the one- and two-shift sieve estimates. The diagonal
term uses the one-shift count; the off-diagonal terms use Romanoff's row
average. -/
theorem rowBound {theta V E1 E2 : ℝ} {z y Y J X k : ℕ}
    (hz : 2 ≤ z) (hθ : 0 ≤ theta) (hθs : theta ≤ 1 / 18)
    (htail : romanoffTail z ≤ theta) (hV : 0 ≤ V) (hE2 : 0 ≤ E2)
    (hE1 : (J : ℝ) * E1 ≤ (3 * theta) * ((J : ℝ) * V) * X)
    (hJE2 : (J : ℝ) ^ 2 * E2 ≤ X)
    (hone : ∀ k ∈ powIndices J,
      ((siftedShiftCandidates {2 ^ k} X z Y).card : ℝ) ≤ V * X + E1)
    (htwo : ∀ k ∈ powIndices J, ∀ l ∈ powIndices J, k ≠ l →
      ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
        V ^ 2 * X * ((1 + theta) * singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) + E2)
    (hk : k ∈ powIndices J) :
    (J : ℝ) * ∑ l ∈ powIndices J, ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
      (2 * ((J : ℝ) * V) ^ 2 + 2 * ((J : ℝ) * V) + 2) * X := by
  classical
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have htail0 := romanoffTail_nonneg z
  have hdiag : ((siftedShiftCandidates {2 ^ k, 2 ^ k} X z Y).card : ℝ) ≤ V * X + E1 := by
    have e : ({2 ^ k, 2 ^ k} : Finset ℕ) = {2 ^ k} := by simp
    rw [e]
    exact hone k hk
  have hc : (((powIndices J).erase k).card : ℝ) ≤ J := by
    have h1 := Finset.card_erase_le (s := powIndices J) (a := k)
    have h2 : (powIndices J).card = J := Finset.card_range J
    exact_mod_cast h1.trans h2.le
  have hs := rowSingular z y J k hz hk
  have hoff : ∑ l ∈ (powIndices J).erase k,
      ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) ≤
      V ^ 2 * X * ((1 + theta) * ((J : ℝ) * (1 + romanoffTail z))) + J * E2 := by
    calc
      _ ≤ ∑ l ∈ (powIndices J).erase k,
          (V ^ 2 * X * ((1 + theta) * singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y)
            + E2) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨hlk, hlJ⟩ := Finset.mem_erase.mp hl
        exact htwo k hk l hlJ (Ne.symm hlk)
      _ = V ^ 2 * X * ((1 + theta) * ∑ l ∈ (powIndices J).erase k,
            singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) +
          (((powIndices J).erase k).card : ℝ) * E2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ ≤ _ := by
        have q1 : V ^ 2 * X * ((1 + theta) * ∑ l ∈ (powIndices J).erase k,
              singularFactor (Nat.dist (2 ^ k) (2 ^ l)) z y) ≤
            V ^ 2 * X * ((1 + theta) * ((J : ℝ) * (1 + romanoffTail z))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by linarith))
            (by positivity)
        have q2 := mul_le_mul_of_nonneg_right hc hE2
        linarith
  have hsplit : ((siftedShiftCandidates {2 ^ k, 2 ^ k} X z Y).card : ℝ) +
      ∑ l ∈ (powIndices J).erase k,
        ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) =
      ∑ l ∈ powIndices J, ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ) :=
    Finset.add_sum_erase (powIndices J)
      (fun l => ((siftedShiftCandidates {2 ^ k, 2 ^ l} X z Y).card : ℝ)) hk
  have hp : (1 + theta) * (1 + romanoffTail z) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htail (by linarith : (0:ℝ) ≤ 1 + theta),
      mul_le_mul_of_nonneg_left hθs hθ]
  have hm : 0 ≤ (J : ℝ) * V := mul_nonneg hJ hV
  have hA : ((J : ℝ) * V) ^ 2 * X * ((1 + theta) * (1 + romanoffTail z)) ≤
      ((J : ℝ) * V) ^ 2 * X * 2 :=
    mul_le_mul_of_nonneg_left hp (by positivity)
  have hB : (3 * theta) * ((J : ℝ) * V) * X ≤ ((J : ℝ) * V) * X := by
    have := mul_le_mul_of_nonneg_right (show 3 * theta ≤ 1 by linarith) (mul_nonneg hm hX)
    linarith
  have hmain := mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) hJ
  rw [← hsplit]
  linarith [hmain, hA, hB, hE1, hJE2]

end Erdos851
