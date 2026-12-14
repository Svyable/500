module

public import Uniform
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Truncated positive projections with a global pair budget

Combine the existing exact pair budget with a finite cutoff on the positive
projection weights. Heredity reduces each finite length to one integer size.
The cardinality grouping and binomial recurrence adapt ShortenedMoment
at bf75aee6068cca6185e673b8a2edaf562e3f3623; the new bound uses a different
global negative-term estimate. All threshold tests use exact rationals.
-/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem trunc_sum_by_size (n : ℕ) (f : ℕ → ℚ) :
    (∑ I : Finset (Fin n), f I.card) =
      ∑ k ∈ range (n+1), (n.choose k : ℚ) * f k := by
  classical
  have hm (I : Finset (Fin n)) (_ : I ∈ (univ : Finset (Finset (Fin n)))) :
      I.card ∈ range (n+1) := by
    have h : I.card ≤ n := by simpa using I.card_le_univ
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' (g := fun I : Finset (Fin n) => I.card) hm f]
  apply sum_congr rfl
  intro k _
  have eq : ((univ : Finset (Finset (Fin n))).filter fun I => I.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext I
    simp
  rw [sum_const,nsmul_eq_mul,eq,card_powersetCard,card_univ,Fintype.card_fin]

def truncChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => truncChoose n k * (n-k) / (k+1)

theorem truncChoose_eq (n k : ℕ) : truncChoose n k = n.choose k := by
  induction k with
  | zero => simp [truncChoose]
  | succ k ih =>
    rw [truncChoose,ih,← Nat.choose_succ_right_eq]
    simp

def truncAccum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => truncAccum f k + f k

theorem truncAccum_eq (f : ℕ → ℚ) (k : ℕ) :
    truncAccum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [truncAccum]
  | succ k ih => rw [truncAccum,ih,sum_range_succ]

def truncWeight (n k : ℕ) : ℚ :=
  if 4 ≤ k ∧ k ≤ n/3+1 then (k:ℚ)-4 else 0

theorem truncWeight_bounds (n k : ℕ) :
    0 ≤ truncWeight n k ∧ truncWeight n k ≤ (k:ℚ)-4+loss 4 k := by
  by_cases hk : 4 ≤ k
  · have hq : (4:ℚ) ≤ k := by exact_mod_cast hk
    rw [loss,Nat.sub_eq_zero_of_le hk,Nat.cast_zero,add_zero]
    unfold truncWeight
    split_ifs <;> constructor <;> linarith
  · have hle : k ≤ 4 := by omega
    rw [truncWeight,ite_eq_right (show ¬ (4 ≤ k ∧ k ≤ n/3+1) from fun hh => hk hh.1),
      loss,Nat.cast_sub hle]
    constructor <;> norm_num <;> linarith

theorem truncated_local (C : Finset (W n)) (I : Finset (Fin n)) :
    truncWeight n I.card * ((C.card:ℚ)^2*(1/3:ℚ)^I.card-C.card) ≤
      ((I.card:ℚ)-4)*coll C I + coll C I*loss 4 I.card := by
  obtain ⟨hw,hupper⟩ := truncWeight_bounds n I.card
  have h1 : (C.card:ℚ)^2*(1/3:ℚ)^I.card-C.card ≤ coll C I := by
    linarith only [projection C I]
  calc
    _ ≤ truncWeight n I.card * coll C I := mul_le_mul_of_nonneg_left h1 hw
    _ ≤ ((I.card:ℚ)-4+loss 4 I.card)*coll C I :=
      mul_le_mul_of_nonneg_right hupper (coll_range C I).1
    _ = _ := by ring

def posA (n : ℕ) : ℚ :=
  truncAccum (fun k => (truncChoose n k:ℚ)*truncWeight n k*(1/3:ℚ)^k) (n+1)

def posB (n : ℕ) : ℚ :=
  truncAccum (fun k => (truncChoose n k:ℚ)*truncWeight n k) (n+1)

def truncQ (n : ℕ) (m : ℚ) : ℚ :=
  (posA n-76)*m^2 + ((31/4:ℚ)*2^n-posB n)*m

/-- Direct finite polynomial; no continuous tail or numerical optimizer. -/
theorem truncated_pair_quadratic (h : Trifferent C) :
    truncQ n C.card ≤ 8*3^n := by
  have H := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) fun I _ => truncated_local C I
  rw [trunc_sum_by_size n (fun k => truncWeight n k *
    ((C.card:ℚ)^2*(1/3:ℚ)^k-C.card)),sum_add_distrib] at H
  have left : (∑ k ∈ range (n+1), (n.choose k:ℚ)* (truncWeight n k *
      ((C.card:ℚ)^2*(1/3:ℚ)^k-C.card))) =
      posA n*(C.card:ℚ)^2-posB n*C.card := by
    have each (k : ℕ) : (n.choose k:ℚ)*(truncWeight n k *
        ((C.card:ℚ)^2*(1/3:ℚ)^k-C.card)) =
        ((n.choose k:ℚ)*truncWeight n k*(1/3:ℚ)^k)*(C.card:ℚ)^2 -
        ((n.choose k:ℚ)*truncWeight n k)*C.card := by ring
    rw [sum_congr rfl (fun k _ => each k),sum_sub_distrib,← sum_mul,← sum_mul]
    simp only [posA,posB,truncAccum_eq,truncChoose_eq]
  rw [left] at H
  have nz : 0 ≤ (deviation C:ℚ) := by exact_mod_cast deviation_nonneg C
  unfold truncQ
  linarith only [H,signed_moment h,budget h,nz]

/-- The linear correction grows with length. -/
def saving (n : ℕ) : ℚ :=
  if n < 20 then 101/10 else if n < 40 then 12 else if n < 70 then 16 else 20

theorem saving_nonneg (n : ℕ) : 0 ≤ saving n := by
  unfold saving
  split_ifs <;> norm_num

def normSize (n m : ℕ) : ℚ := m*(2/3:ℚ)^n

/-- A literal finite threshold table. The kernel verifies all of its uses. -/
def badCard : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 7
  | 4 => 10
  | 5 => 14
  | 6 => 19
  | 7 => 27
  | 8 => 38
  | 9 => 55
  | 10 => 79
  | 11 => 114
  | 12 => 165
  | 13 => 239
  | 14 => 349
  | 15 => 509
  | 16 => 745
  | 17 => 1091
  | 18 => 1600
  | 19 => 2348
  | 20 => 3326
  | 21 => 4895
  | 22 => 7211
  | 23 => 10630
  | 24 => 15681
  | 25 => 23144
  | 26 => 34180
  | 27 => 50503
  | 28 => 74658
  | 29 => 110415
  | 30 => 163369
  | 31 => 241815
  | 32 => 358064
  | 33 => 530386
  | 34 => 785903
  | 35 => 1164888
  | 36 => 1727151
  | 37 => 2561538
  | 38 => 3800052
  | 39 => 5638852
  | 40 => 7922747
  | 41 => 11769779
  | 42 => 17488352
  | 43 => 25990452
  | 44 => 38633108
  | 45 => 57435852
  | 46 => 85404553
  | 47 => 127013720
  | 48 => 188924889
  | 49 => 281056789
  | 50 => 418179676
  | 51 => 622290840
  | 52 => 926154348
  | 53 => 1378576116
  | 54 => 2052265756
  | 55 => 3055554709
  | 56 => 4549863705
  | 57 => 6775742529
  | 58 => 10091692169
  | 59 => 15032048525
  | 60 => 22393293478
  | 61 => 33362763964
  | 62 => 49710599940
  | 63 => 74076022942
  | 64 => 110394332523
  | 65 => 164533832467
  | 66 => 245245960110
  | 67 => 365582725258
  | 68 => 545011432636
  | 69 => 812569898308
  | 70 => 1162310155791
  | 71 => 1733675148125
  | 72 => 2586088678669
  | 73 => 3857876809035
  | 74 => 5755483773149
  | 75 => 8587033498563
  | 76 => 12812434540813
  | 77 => 19118186738304
  | 78 => 28529072789435
  | 79 => 42574929296955
  | 80 => 63539670368516
  | 81 => 94833147743153
  | 82 => 141546463462820
  | 83 => 211281274433234
  | 84 => 315388328515550
  | 85 => 470817248770565
  | 86 => 702879342987506
  | 87 => 1049374256644390
  | 88 => 1566753960631794
  | 89 => 2339330258917748
  | 90 => 3493029092545732
  | 91 => 5215937664602976
  | 92 => 7789000252830591
  | 93 => 11631876996286578
  | 94 => 17371458170554757
  | 95 => 25944229872571532
  | 96 => 38749221487838476
  | 97 => 57876536363532530
  | 98 => 86448828277043739
  | 99 => 129131560703062613
  | 100 => 192895497646609814
  | 101 => 288156144359293916
  | 102 => 430476540919639664
  | 103 => 643112012816865774
  | 104 => 960813301040408086
  | 105 => 1435510504580436467
  | 106 => 2144808219799769679
  | 107 => 3204682609571396274
  | 108 => 4788459314673877138
  | 109 => 7155179912016387099
  | 110 => 10692002651302304038
  | 111 => 15977582581555376098
  | 112 => 23876813876733839618
  | 113 => 35682456834139870320
  | 114 => 53326856451648934377
  | 115 => 79698448923350244468
  | 116 => 119114931283937328088
  | 117 => 178030655708718648267
  | 118 => 266094217525264024762
  | 119 => 397729636322818138569
  | _ => 0

def smallD (n : ℕ) : ℚ :=
  if n ≤ 5 then 5/2 else if n ≤ 8 then 2 else if n ≤ 10 then 3/2
  else if n ≤ 12 then 1 else if n ≤ 14 then 1/2 else 0

def smallE (n : ℕ) : ℚ :=
  if n ≤ 5 then 2 else if n ≤ 8 then 4 else if n ≤ 10 then 8
  else if n ≤ 12 then 16 else if n ≤ 14 then 32 else 64

theorem small_support (n : ℕ) : Supports (smallD n) (smallE n) := by
  have h1 : Supports (5/2) 2 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  have h2 : Supports 2 4 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  have h3 : Supports (3/2) 8 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  have h4 : Supports 1 16 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  have h5 : Supports (1/2) 32 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  have h6 : Supports 0 64 := by
    apply support_test _ _ (by norm_num) (by norm_num)
    intro a ha
    interval_cases a <;> decide +kernel
  unfold smallD smallE
  split_ifs <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

def predecessorOK (n : ℕ) : Prop :=
  (n:ℚ)*normSize n (badCard n-1)^2 + saving n*normSize n (badCard n-1) < 32

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem small_guards (n : ℕ) (hn : n < 20) :
    predecessorOK n ∧
      (if n < 4 then 2 < normSize n (badCard n)
       else 8 + smallE n*(3/4:ℚ)^n*normSize n (badCard n)^2 <
         (8-smallD n)*normSize n (badCard n)) := by
  unfold predecessorOK
  interval_cases n <;> decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem medium_guards (n : ℕ) (hn : 20 ≤ n) (hn' : n < 120) :
    predecessorOK n ∧ 8*3^n < truncQ n (badCard n) := by
  unfold predecessorOK
  by_cases h40 : n < 40
  · interval_cases n <;> decide +kernel
  by_cases h70 : n < 70
  · interval_cases n <;> decide +kernel
  by_cases h95 : n < 95
  · interval_cases n <;> decide +kernel
  · interval_cases n <;> decide +kernel

theorem trifferent_of_subset {D : Finset (W n)} (h : Trifferent C) (hD : D ⊆ C) :
    Trifferent D := by
  intro x hx y hy z hz xy xz yz
  exact h x (hD hx) y (hD hy) z (hD hz) xy xz yz

/-- Heredity means only a single integer code size need be ruled out. -/
theorem below_bad_card (h : Trifferent C) (hn : n < 120) : C.card < badCard n := by
  by_contra! hbad
  obtain ⟨D,hD,he⟩ := exists_subset_card_eq hbad
  have hT := trifferent_of_subset h hD
  by_cases h20 : n < 20
  · have hg := (small_guards n h20).2
    by_cases h4 : n < 4
    · rw [ite_eq_left h4] at hg
      have H : normSize n (badCard n) ≤ 2 := by
        simpa only [density,he,normSize] using (density_bounds hT).2
      exact (not_lt_of_ge H) hg
    · rw [ite_eq_right h4] at hg
      have H := shifted hT (small_support n)
      have H' : (8-smallD n)*normSize n (badCard n) ≤
          8+smallE n*(3/4:ℚ)^n*normSize n (badCard n)^2 := by
        simpa only [density,he,normSize] using H
      exact (not_lt_of_ge H') hg
  · have hg := (medium_guards n (by omega) hn).2
    have H := truncated_pair_quadratic hT
    rw [he] at H
    exact (not_lt_of_ge H) hg

theorem finite_adaptive_saving (h : Trifferent C) (hn : n < 120) :
    (n:ℚ)*density C^2 + saving n*density C < 32 := by
  have hc : C.card ≤ badCard n-1 := by
    have := below_bad_card h hn
    omega
  have hm : density C ≤ normSize n (badCard n-1) := by
    unfold density normSize
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (by norm_num) n)
  have H := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (density_bounds h).1 hm 2) (Nat.cast_nonneg (α := ℚ) n)
  have H' := mul_le_mul_of_nonneg_left hm (saving_nonneg n)
  have hg : predecessorOK n := by
    by_cases h20 : n < 20
    · exact (small_guards n h20).1
    · exact (medium_guards n (by omega) hn).1
  unfold predecessorOK at hg
  linarith only [H,H',hg]

/-- Tighter uniform tail constants follow by geometric monotonicity. -/
theorem adaptive_tail_coefficients (n : ℕ) (hn : 120 ≤ n) :
    5/14 * (2 * (n:ℚ) * (28/29:ℚ)^n) + 2048 * (27/32:ℚ)^n ≤ 2 ∧
    3/8 * (2 * (n:ℚ) * (29/30:ℚ)^n) ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (120:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hl : r ≤ 29/30) :
        2 * (n + 1 : ℚ) * r^(n+1) ≤ 2 * (n:ℚ) * r^n := by
      rw [pow_succ]
      have he : ((n:ℚ) + 1) * r ≤ n := by
        linarith [mul_le_mul_of_nonneg_left hl (show (0:ℚ) ≤ n + 1 by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hr n)]
    have he : (27/32:ℚ)^(n+1) ≤ (27/32:ℚ)^n := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0:ℚ) ≤ 27/32) n]
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [step (28/29) (by norm_num) (by norm_num),he,ih.1]
    · linarith only [step (29/30) (by norm_num) le_rfl,ih.2]

theorem adaptive_tail_saving (h : Trifferent C) (hn : 120 ≤ n) :
    (n:ℚ)*density C^2 + 20*density C < 32 := by
  obtain ⟨a,b⟩ := adaptive_tail_coefficients n hn
  have hm := (density_bounds h).1
  have hq : ((n:ℚ)-18)*density C^2 + 30*density C ≤ 32 := by
    linarith only [finite_size h,defect_nonneg C,
      mul_le_mul_of_nonneg_right a (sq_nonneg (density C)),
      mul_le_mul_of_nonneg_right b hm]
  have hnR : (120:ℚ) ≤ n := by exact_mod_cast hn
  by_contra! bad
  have mp : 0 < density C := by
    by_contra! hz
    have eq : density C = 0 := le_antisymm hz hm
    norm_num [eq] at bad
  have H : 10*density C ≤ 18*density C^2 := by linarith only [hq,bad]
  have H' : (10:ℚ) ≤ 18*density C := by
    apply (mul_le_mul_iff_right₀ mp).mp
    nlinarith only [H]
  have hl : (5/9:ℚ) ≤ density C := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 5/9) hl 2
  have h1 := mul_le_mul (show (102:ℚ) ≤ (n:ℚ)-18 by linarith)
    hsq (sq_nonneg (5/9:ℚ)) (show (0:ℚ) ≤ n-18 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℚ) ≤ 30)
  linarith only [hq,h1,h2]

/-- All lengths, no small-code classification or external search oracle. -/
theorem adaptive_saving (h : Trifferent C) :
    (n:ℚ)*density C^2 + saving n*density C < 32 := by
  by_cases hn : n < 120
  · exact finite_adaptive_saving h hn
  have hs : saving n = 20 := by
    simp [saving,show ¬ n < 20 by omega,show ¬ n < 40 by omega,show ¬ n < 70 by omega]
  rw [hs]
  exact adaptive_tail_saving h (by omega)

theorem saving_ge (n : ℕ) : (101/10:ℚ) ≤ saving n := by
  unfold saving
  split_ifs <;> norm_num

theorem uniform_ten_point_one (h : Trifferent C) :
    (n:ℚ)*density C^2 + (101/10:ℚ)*density C < 32 := by
  linarith only [adaptive_saving h,mul_le_mul_of_nonneg_right (saving_ge n) (density_bounds h).1]

theorem twenty_from_seventy (h : Trifferent C) (hn : 70 ≤ n) :
    (n:ℚ)*density C^2 + 20*density C < 32 := by
  have hs : saving n = 20 := by
    simp [saving,show ¬ n < 20 by omega,show ¬ n < 40 by omega,show ¬ n < 70 by omega]
  simpa only [hs] using adaptive_saving h

end Contact399

namespace Trifference
/-- Exact unrestricted endpoint in the original ternary-word language. -/
theorem adaptive_linear_saving (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    (n:ℚ)*((C.card:ℚ)*(2/3:ℚ)^n)^2 +
      Contact399.saving n*((C.card:ℚ)*(2/3:ℚ)^n) < 32 :=
  Contact399.adaptive_saving (C := C) h

end Trifference

#print axioms Contact399.trunc_sum_by_size
#print axioms Contact399.truncChoose_eq
#print axioms Contact399.truncated_pair_quadratic
#print axioms Contact399.small_support
#print axioms Contact399.small_guards
#print axioms Contact399.medium_guards
#print axioms Contact399.below_bad_card
#print axioms Contact399.finite_adaptive_saving
#print axioms Contact399.adaptive_tail_coefficients
#print axioms Contact399.adaptive_tail_saving
#print axioms Contact399.adaptive_saving
#print axioms Contact399.uniform_ten_point_one
#print axioms Contact399.twenty_from_seventy
#print axioms Trifference.adaptive_linear_saving
