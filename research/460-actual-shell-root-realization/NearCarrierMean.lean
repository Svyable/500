/- Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0 -/
module
public import ShellRootRealization
@[expose] public section

open Finset
open scoped BigOperators

namespace FCReference.Erdos460

def nearPrimes (b : ℕ) : Finset ℕ :=
  (Icc (2*b) (5*b)).filter Nat.Prime

def nearLabels (n b : ℕ) : Finset ℕ :=
  (nearPrimes b).filter fun p => b < n ∧ p ∣ n-b

def orderedPairs (L : Finset ℕ) : Finset (ℕ × ℕ) :=
  (L ×ˢ L).filter fun x => x.1 ≠ x.2

noncomputable def roughValues (T b : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 T).filter fun t => ∀ q, q.Prime → q ≤ b → ¬ q ∣ t

noncomputable def roughHits (N b p : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n => b<n ∧ p ∣ n-b ∧ ShellRough n b

private theorem translate_div_injective (A B : Finset ℕ) (b p : ℕ)
    (h : ∀ n ∈ A, b < n ∧ p ∣ n-b ∧ (n-b)/p ∈ B) :
    A.card ≤ B.card := by
  refine Finset.card_le_card_of_injOn (fun n => (n-b)/p) (fun n hn => (h n hn).2.2) ?_
  intro n hn m hm he
  have he' := congrArg (fun t : ℕ => t*p) he
  rw [Nat.div_mul_cancel (h n hn).2.1, Nat.div_mul_cancel (h m hm).2.1] at he'
  have hn' := (h n hn).1
  have hm' := (h m hm).1
  omega

/-- Count of positive translated multiples, with no interval end-point overcharge. -/
theorem near_hit_count (N b p : ℕ) (hp : 0 < p) :
    (((Icc 1 N).filter (fun n => b<n ∧ p ∣ n-b)).card : ℝ) ≤
      (N : ℝ)/(p : ℝ) := by
  let A := (Icc 1 N).filter (fun n => b<n ∧ p ∣ n-b)
  have hcard : A.card ≤ N/p := by
    calc
      _ ≤ (Icc 1 (N/p)).card := translate_div_injective A _ b p (by
        intro n hn
        obtain ⟨hnI,hnb,hd⟩ := Finset.mem_filter.mp hn
        have hnN := (Finset.mem_Icc.mp hnI).2
        have hmul := Nat.div_mul_cancel hd
        have hpos : 0 < (n-b)/p := by
          exact Nat.pos_of_ne_zero (fun he => by
            rw [he,zero_mul] at hmul
            omega)
        exact ⟨hnb,hd,Finset.mem_Icc.mpr
          ⟨hpos,Nat.div_le_div_right (show n-b ≤ N by omega)⟩⟩)
      _ = _ := by simp
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  apply (le_div_iff₀ hp').mpr
  exact_mod_cast (Nat.mul_le_mul_right p hcard).trans (Nat.div_mul_le_self N p)

/-- A genuine rough owner with a large prime label gives a rough quotient. -/
theorem rough_hit_count (N b p : ℕ) :
    (roughHits N b p).card ≤ (roughValues (N/p) b).card := by
  classical
  apply translate_div_injective _ _ b p
  intro n hn
  obtain ⟨hnI,hnb,hd,hr⟩ := Finset.mem_filter.mp hn
  have hnN := (Finset.mem_Icc.mp hnI).2
  have hmul := Nat.div_mul_cancel hd
  have hpos : 0 < (n-b)/p := by
    exact Nat.pos_of_ne_zero (fun he => by
      rw [he,zero_mul] at hmul
      omega)
  refine ⟨hnb,hd,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hpos,Nat.div_le_div_right (show n-b ≤ N by omega)⟩,?_⟩⟩
  intro q hq hqb hqt
  apply hr.2 q hq hqb
  rw [← hmul]
  exact dvd_mul_of_dvd_left hqt p

/-- The classical rough-count input is kept explicit: #273 supplies
the interval sieve, the small-quotient case contributes the extra one. -/
theorem rough_hit_budget (N b p : ℕ) (hb : 0<b) (hp : 0<p) (C : ℝ)
    (hC : 0≤C)
    (hrough : ∀ T b, 0<b →
      ((roughValues T b).card : ℝ) ≤ 1 + C*(T:ℝ)/Real.log (2*(b:ℝ))) :
    ((roughHits N b p).card : ℝ) ≤
      1+C*((N:ℝ)/(p:ℝ))/Real.log (2*(b:ℝ)) := by
  classical
  have h := rough_hit_count N b p
  have hp' : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  have hdiv : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/(p:ℝ) := by
    apply (le_div_iff₀ hp').mpr
    exact_mod_cast Nat.div_mul_le_self N p
  have hb' : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hlog : 0≤ Real.log (2*(b:ℝ)) := Real.log_nonneg (by linarith)
  exact (Nat.cast_le.mpr h).trans ((hrough (N/p) b hb).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiv hC) hlog)))

/-- Unrestricted ordered pair collision count, without a selected-owner premise. -/
theorem pair_hit_budget (N b p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (((Icc 1 N).filter (fun n => b<n ∧ p∣n-b ∧ q∣n-b)).card : ℝ) ≤
      (N:ℝ)/((p:ℝ)*(q:ℝ)) := by
  have hcop : p.Coprime q := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rcases hq.eq_one_or_self_of_dvd p hd with he | he
    · have := hp.two_le
      omega
    · exact hne he
  have hsub : (Icc 1 N).filter (fun n => b<n ∧ p∣n-b ∧ q∣n-b) ⊆
      (Icc 1 N).filter (fun n => b<n ∧ p*q∣n-b) := by
    intro n hn
    obtain ⟨hnI,hnb,hp',hq'⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI,hnb,hcop.mul_dvd_of_dvd_of_dvd hp' hq'⟩
  simpa only [Nat.cast_mul] using
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (near_hit_count N b (p*q) (Nat.mul_pos hp.pos hq.pos))

private theorem card_le_one_add_pairs (L : Finset ℕ) :
    L.card ≤ 1+(orderedPairs L).card := by
  by_cases h : L.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hcard : (L.erase p).card ≤ (orderedPairs L).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q,p)) ?_ ?_
      · intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem,hp⟩,hne⟩
      · intro x _ y _ he
        exact congrArg Prod.fst he
    rw [Finset.card_erase_of_mem hp] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

noncomputable def roughRow (n b : ℕ) : ℝ := by
  classical
  exact if ShellRough n b then ((nearLabels n b).card : ℝ)/(b:ℝ) else 0

noncomputable def pairRow (n b : ℕ) : ℝ :=
  ((orderedPairs (nearLabels n b)).card : ℝ)/(b:ℝ)

noncomputable def nearWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ b ∈ A, ((nearLabels n b).card : ℝ)/(b:ℝ)

noncomputable def properRow (n b : ℕ) : ℝ := by
  classical
  exact if ShellRough n b then 0 else 1/(b:ℝ)

noncomputable def offsetProper (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ b ∈ A, properRow n b

theorem row_decomposition (n b : ℕ) :
    ((nearLabels n b).card : ℝ)/(b:ℝ) ≤
      properRow n b + roughRow n b + pairRow n b := by
  classical
  by_cases h : ShellRough n b
  · simp only [h,ite_true,properRow,roughRow,zero_add]
    exact le_add_of_nonneg_right (by unfold pairRow; positivity)
  · simp only [h,ite_false,properRow,roughRow,add_zero,pairRow,← add_div]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast card_le_one_add_pairs (nearLabels n b)) (Nat.cast_nonneg b)

/-- Ledger at an actual endpoint: A consists of its selected positive offsets.
The estimate only needs that A lies in the positive truncated interval. -/
theorem near_pointwise_decomposition (n N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) :
    nearWeight n A ≤ offsetProper n A +
      (∑ b ∈ Icc 1 N, roughRow n b) + ∑ b ∈ Icc 1 N, pairRow n b := by
  classical
  unfold nearWeight offsetProper
  calc
    _ ≤ ∑ b ∈ A, (properRow n b +
        roughRow n b + pairRow n b) := Finset.sum_le_sum fun b _ => row_decomposition n b
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact add_le_add (add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg hA (fun b _ _ => by
          unfold roughRow; split <;> positivity)))
        (Finset.sum_le_sum_of_subset_of_nonneg hA (fun b _ _ => by
          unfold pairRow; positivity))

noncomputable def roughIndicator (n b p : ℕ) : ℝ := by
  classical
  exact if b<n ∧ p∣n-b ∧ ShellRough n b then 1 else 0

private theorem roughRow_sum (n b : ℕ) :
    roughRow n b = (∑ p ∈ nearPrimes b, roughIndicator n b p)/(b:ℝ) := by
  classical
  unfold roughIndicator
  by_cases h : ShellRough n b
  · simp only [roughRow,h,ite_true]
    congr 1
    calc
      _ = ∑ p ∈ nearLabels n b, (1:ℝ) := by simp
      _ = _ := by simp [nearLabels]
  · simp [roughRow,h]

private theorem pairRow_sum (n b : ℕ) :
    pairRow n b = (∑ p ∈ nearPrimes b, ∑ q ∈ nearPrimes b,
      if p ≠ q ∧ b<n ∧ p∣n-b ∧ q∣n-b then (1:ℝ) else 0)/(b:ℝ) := by
  classical
  unfold pairRow
  congr 1
  calc
    _ = ∑ pq ∈ orderedPairs (nearLabels n b), (1:ℝ) := by simp
    _ = ∑ p ∈ nearLabels n b, ∑ q ∈ nearLabels n b,
        if p≠q then (1:ℝ) else 0 := by
      rw [orderedPairs,Finset.sum_filter,Finset.sum_product]
    _ = _ := by
      simp only [nearLabels,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hb : b<n <;> by_cases hp : p∣n-b <;> simp [hb,hp]
      all_goals
        calc
          _ = ∑ q ∈ nearPrimes b, if (¬p=q ∧ q∣n-b) then (1:ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases hq : q∣n-b <;> by_cases he : p=q <;> simp [hq,he]
          _ = _ := by rw [← Finset.sum_filter]; simp

theorem rough_row_mean_budget (N b : ℕ) (hb : 0<b) (C : ℝ) (hC : 0≤C)
    (hrough : ∀ T b, 0<b →
      ((roughValues T b).card : ℝ) ≤ 1+C*(T:ℝ)/Real.log (2*(b:ℝ))) :
    (∑ n ∈ Icc 1 N, roughRow n b) ≤
      (∑ p ∈ nearPrimes b, (1+C*((N:ℝ)/(p:ℝ))/Real.log (2*(b:ℝ))))/(b:ℝ) := by
  classical
  simp_rw [roughRow_sum,roughIndicator]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2.pos
  calc
    _ = ((roughHits N b p).card:ℝ) := by
      rw [roughHits,← Finset.sum_filter]
      simp
    _ ≤ _ := rough_hit_budget N b p hb hp' C hC hrough

theorem pair_row_mean_budget (N b : ℕ) :
    (∑ n ∈ Icc 1 N, pairRow n b) ≤
      (∑ p ∈ nearPrimes b, ∑ q ∈ nearPrimes b, (N:ℝ)/((p:ℝ)*(q:ℝ)))/(b:ℝ) := by
  classical
  simp_rw [pairRow_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q hq
  by_cases hne : p≠q
  · calc
      _ = (((Icc 1 N).filter (fun n => b<n ∧ p∣n-b ∧ q∣n-b)).card:ℝ) := by
        rw [← Finset.sum_filter]
        simp_all
      _ ≤ _ := pair_hit_budget N b p q (Finset.mem_filter.mp hp).2
        (Finset.mem_filter.mp hq).2 hne
  · simp [hne]
    positivity

private theorem near_card_le (b : ℕ) (hb : 0<b) : (nearPrimes b).card ≤ 6*b := by
  have hsub : nearPrimes b ⊆ range (5*b+1) := by
    intro p hp
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_range.mpr (by omega)
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  omega

theorem rough_budget_scalar (N b : ℕ) (hb : 0<b) (C B : ℝ) (hC : 0≤C)
    (hBand : ∑ p ∈ nearPrimes b, 1/(p:ℝ) ≤ B/Real.log (2*(b:ℝ))) :
    (∑ p ∈ nearPrimes b, (1+C*((N:ℝ)/(p:ℝ))/Real.log (2*(b:ℝ))))/(b:ℝ) ≤
      6 + C*(N:ℝ)*B*(1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2) := by
  have hb' : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hl : 0<Real.log (2*(b:ℝ)) := Real.log_pos (by linarith)
  have hc : ((nearPrimes b).card:ℝ) ≤ 6*(b:ℝ) := by
    exact_mod_cast near_card_le b hb
  have he : (∑ p ∈ nearPrimes b, C*((N:ℝ)/(p:ℝ))/Real.log (2*(b:ℝ))) =
      (C*(N:ℝ)/Real.log (2*(b:ℝ)))*(∑ p ∈ nearPrimes b, 1/(p:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [Finset.sum_add_distrib,he]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  apply (div_le_iff₀ hb').mpr
  calc
    _ ≤ 6*(b:ℝ) + (C*(N:ℝ)/Real.log (2*(b:ℝ)))*(B/Real.log (2*(b:ℝ))) :=
      add_le_add hc (mul_le_mul_of_nonneg_left hBand (by positivity))
    _ = _ := by field_simp [ne_of_gt hb',ne_of_gt hl]

theorem pair_budget_scalar (N b : ℕ) (hb : 0<b) (B : ℝ)
    (hB : 0≤B)
    (hBand : ∑ p ∈ nearPrimes b, 1/(p:ℝ) ≤ B/Real.log (2*(b:ℝ))) :
    (∑ p ∈ nearPrimes b, ∑ q ∈ nearPrimes b, (N:ℝ)/((p:ℝ)*(q:ℝ)))/(b:ℝ) ≤
      (N:ℝ)*B^2*(1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2) := by
  have hb' : (0:ℝ)<(b:ℝ) := by exact_mod_cast hb
  have hb1 : (1:ℝ)≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hl : 0<Real.log (2*(b:ℝ)) := Real.log_pos (by linarith)
  let V := ∑ p ∈ nearPrimes b, 1/(p:ℝ)
  have hV : 0≤V := Finset.sum_nonneg fun _ _ => by positivity
  have he : (∑ p ∈ nearPrimes b, ∑ q ∈ nearPrimes b, (N:ℝ)/((p:ℝ)*(q:ℝ))) =
      (N:ℝ)*V^2 := by
    calc
      _ = ∑ p ∈ nearPrimes b, ((N:ℝ)*(1/(p:ℝ)))*V := by
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [V]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]; ring
  have hs : V^2 ≤ (B/Real.log (2*(b:ℝ)))^2 := by
    have hle : V≤B/Real.log (2*(b:ℝ)) := hBand
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0≤B/Real.log (2*(b:ℝ))+V by positivity)]
  rw [he]
  apply (div_le_iff₀ hb').mpr
  calc
    _ ≤ (N:ℝ)*(B/Real.log (2*(b:ℝ)))^2 :=
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
    _ = _ := by field_simp [ne_of_gt hb',ne_of_gt hl]

/-- The hypotheses below are the precise analytic seams, not new axioms.
The upper rough count is the #273 interval sieve with the unit case added;
the prime reciprocal band and log-square sum follow from the classical
Chebyshev bound and the integral test, respectively. The proper-cost bound
is supplied by the separate actual proper-mean certificate. -/
noncomputable def jointNearCost (n : ℕ) (A : Finset ℕ) : ℝ :=
  nearWeight n A + offsetProper n A + ∑ b ∈ Icc 1 n, pairRow n b

theorem near_joint_mean_explicit (N : ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ n ∈ Icc 1 N, A n ⊆ Icc 1 n)
    (C B S M : ℝ) (hC : 0≤C) (hB : 0≤B)
    (hrough : ∀ T b, 0<b →
      ((roughValues T b).card : ℝ) ≤ 1+C*(T:ℝ)/Real.log (2*(b:ℝ)))
    (hBand : ∀ b, 0<b →
      ∑ p ∈ nearPrimes b, 1/(p:ℝ) ≤ B/Real.log (2*(b:ℝ)))
    (hSeries : ∑ b ∈ Icc 1 N, 1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2 ≤ S)
    (hProper : ∑ n ∈ Icc 1 N, offsetProper n (A n) ≤ M*(N:ℝ)) :
    (∑ n ∈ Icc 1 N, jointNearCost n (A n)) ≤
      (2*M+6+C*B*S+2*B^2*S)*(N:ℝ) := by
  classical
  let I := Icc 1 N
  have hbpos : ∀ b ∈ I, 0<b := fun b hb => (Finset.mem_Icc.mp hb).1
  have hroughsum : (∑ n ∈ I, ∑ b ∈ I, roughRow n b) ≤
      6*(N:ℝ) + C*(N:ℝ)*B*S := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ b ∈ I, (6+C*(N:ℝ)*B*(1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2)) :=
        Finset.sum_le_sum fun b hb => (rough_row_mean_budget N b (hbpos b hb) C hC hrough).trans
          (rough_budget_scalar N b (hbpos b hb) C B hC (hBand b (hbpos b hb)))
      _ = 6*(N:ℝ) + (C*(N:ℝ)*B)*(∑ b ∈ I, 1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        simp [I,mul_comm]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hSeries
        (show 0≤C*(N:ℝ)*B by positivity))
  have hpairsum : (∑ n ∈ I, ∑ b ∈ I, pairRow n b) ≤ (N:ℝ)*B^2*S := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ b ∈ I, (N:ℝ)*B^2*(1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2) :=
        Finset.sum_le_sum fun b hb => (pair_row_mean_budget N b).trans
          (pair_budget_scalar N b (hbpos b hb) B hB (hBand b (hbpos b hb)))
      _ = _ * (∑ b ∈ I, 1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSeries (by positivity)
  have hrow : ∀ n ∈ I, jointNearCost n (A n) ≤
      2*offsetProper n (A n) + (∑ b ∈ I, roughRow n b) +
        2*(∑ b ∈ I, pairRow n b) := by
    intro n hn
    have hnN := (Finset.mem_Icc.mp hn).2
    have hsubset : Icc 1 n ⊆ I := by
      intro b hb
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hb
      exact Finset.mem_Icc.mpr ⟨h1,h2.trans hnN⟩
    have hnear := near_pointwise_decomposition n N (A n) ((hA n hn).trans hsubset)
    have hpair : (∑ b ∈ Icc 1 n, pairRow n b) ≤ ∑ b ∈ I, pairRow n b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun b _ _ => by unfold pairRow; positivity)
    unfold jointNearCost
    linarith
  calc
    _ ≤ ∑ n ∈ I, (2*offsetProper n (A n) + (∑ b ∈ I, roughRow n b) +
      2*(∑ b ∈ I, pairRow n b)) := Finset.sum_le_sum hrow
    _ = 2*(∑ n ∈ I, offsetProper n (A n)) + (∑ n ∈ I, ∑ b ∈ I, roughRow n b) +
        2*(∑ n ∈ I, ∑ b ∈ I, pairRow n b) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ 2*(M*(N:ℝ)) + (6*(N:ℝ)+C*(N:ℝ)*B*S) + 2*((N:ℝ)*B^2*S) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hProper (by norm_num)) hroughsum)
        (mul_le_mul_of_nonneg_left hpairsum (by norm_num))
    _ = _ := by ring

/-- A bounded average of nonnegative costs gives a cofinal bounded subsequence. -/
theorem cofinal_of_uniform_mean (f : ℕ → ℝ) (M : ℝ)
    (hM : 0≤M) (hf : ∀ n, 0≤f n)
    (hmean : ∀ N, (∑ n ∈ Icc 1 N, f n) ≤ M*(N:ℝ)) :
    ∀ K, ∃ n≥K, f n≤M+1 := by
  intro K
  by_contra! h
  let L := max 1 K
  have hL : 1 ≤ L := le_max_left 1 K
  have hK : K ≤ L := le_max_right 1 K
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)*(M+2))
  have hL' : (1:ℝ)≤(L:ℝ) := by exact_mod_cast hL
  have hNL' : (L:ℝ)≤(N:ℝ) := by
    nlinarith [mul_nonneg (show 0≤(L:ℝ) by positivity) hM]
  have hNL : L≤N := by exact_mod_cast hNL'
  have hsub : Icc L N ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hnL,hnN⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hL.trans hnL,hnN⟩
  have hlow : ((Icc L N).card:ℝ)*(M+1) ≤ ∑ n ∈ Icc L N, f n := by
    calc
      _ = ∑ _n ∈ Icc L N, (M+1) := by simp [mul_add]
      _ ≤ _ := Finset.sum_le_sum fun n hn =>
        le_of_lt (h n (hK.trans (Finset.mem_Icc.mp hn).1))
  have hup : (∑ n ∈ Icc L N, f n) ≤ M*(N:ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)).trans (hmean N)
  have hc : ((Icc L N).card:ℝ) = (N:ℝ)+1-(L:ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (show L≤N+1 by omega),Nat.cast_add,Nat.cast_one]
  rw [hc] at hlow
  nlinarith [mul_nonneg hM (sub_nonneg.mpr hL')]

/-- The actual near-owner carrier and collision budget have a simultaneous
cofinal bound, once the explicit rough, prime-band, summability and proper-mean
inputs are supplied. This says nothing about full or rough divergence. -/
theorem near_joint_cofinal (A : ℕ → Finset ℕ) (hA : ∀ n, A n ⊆ Icc 1 n)
    (C B S M : ℝ) (hC : 0≤C) (hB : 0≤B) (hS : 0≤S) (hM : 0≤M)
    (hrough : ∀ T b, 0<b →
      ((roughValues T b).card : ℝ) ≤ 1+C*(T:ℝ)/Real.log (2*(b:ℝ)))
    (hBand : ∀ b, 0<b →
      ∑ p ∈ nearPrimes b, 1/(p:ℝ) ≤ B/Real.log (2*(b:ℝ)))
    (hSeries : ∀ N : ℕ, ∑ b ∈ Icc 1 N, 1/(b:ℝ)/(Real.log (2*(b:ℝ)))^2 ≤ S)
    (hProper : ∀ N : ℕ, ∑ n ∈ Icc 1 N, offsetProper n (A n) ≤ M*(N:ℝ)) :
    ∀ K, ∃ n≥K, jointNearCost n (A n) ≤ 2*M+6+C*B*S+2*B^2*S+1 := by
  apply cofinal_of_uniform_mean (fun n => jointNearCost n (A n))
    (2*M+6+C*B*S+2*B^2*S) (by positivity)
  · intro n
    classical
    unfold jointNearCost nearWeight offsetProper properRow pairRow
    apply add_nonneg
    · apply add_nonneg
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact Finset.sum_nonneg fun _ _ => by positivity
  · intro N
    exact near_joint_mean_explicit N A (fun n _ => hA n) C B S M hC hB
      hrough hBand (hSeries N) (hProper N)

end FCReference.Erdos460

#print axioms FCReference.Erdos460.near_hit_count
#print axioms FCReference.Erdos460.rough_hit_count
#print axioms FCReference.Erdos460.rough_hit_budget
#print axioms FCReference.Erdos460.pair_hit_budget
#print axioms FCReference.Erdos460.row_decomposition
#print axioms FCReference.Erdos460.near_pointwise_decomposition
#print axioms FCReference.Erdos460.rough_row_mean_budget
#print axioms FCReference.Erdos460.pair_row_mean_budget
#print axioms FCReference.Erdos460.rough_budget_scalar
#print axioms FCReference.Erdos460.pair_budget_scalar
#print axioms FCReference.Erdos460.near_joint_mean_explicit
#print axioms FCReference.Erdos460.cofinal_of_uniform_mean
#print axioms FCReference.Erdos460.near_joint_cofinal
