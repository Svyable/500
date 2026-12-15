import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ProofAtlas500.Heilbronn

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

/-- Twice the signed area, in the 6 by 9 rectangle. -/
def D (a b c d e f : ℝ) : ℝ := (c-a)*(f-b) - (e-a)*(d-b)

private theorem variation {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| ≤ r) : |x-y| + |y-z| + |z-x| ≤ 4*r := by
  obtain ⟨_, _⟩ := abs_le.mp hx
  obtain ⟨_, _⟩ := abs_le.mp hy
  obtain ⟨_, _⟩ := abs_le.mp hz
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

private theorem rectangle {x y z u v w r s : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (hu : |u| ≤ s) (hv : |v| ≤ s) (hw : |w| ≤ s) :
    |D x u y v z w| ≤ 4*r*s := by
  unfold D
  rw [show (y-x)*(w-u)-(z-x)*(v-u) = (z-y)*u + (x-z)*v + (y-x)*w by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have h := mul_le_mul_of_nonneg_right (variation hz hy hx) ((abs_nonneg u).trans hu)
  linarith only [h, mul_le_mul_of_nonneg_left hu (abs_nonneg (z-y)),
    mul_le_mul_of_nonneg_left hv (abs_nonneg (x-z)),
    mul_le_mul_of_nonneg_left hw (abs_nonneg (y-x))]


private theorem term {a b x w t : ℝ} (ha : 0 ≤ a ∧ a ≤ w)
    (hb : 0 ≤ b ∧ b ≤ w) (hx : |x| ≤ t) :
    -(w*t) ≤ (a-b)*x := by
  have h : |a-b| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
  exact (abs_le.mp (show |(a-b)*x| ≤ w*t by
    rw [abs_mul]
    exact mul_le_mul h hx (abs_nonneg _) (by linarith))).1

/-- The sign cannot flip inside the box. The tangent inequality loses at
most the determinant of the displacements. -/
private theorem contact {a b c d e f x u y v z w r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 6) (hb : 0 ≤ b ∧ b ≤ 9)
    (hc : 0 ≤ c ∧ c ≤ 6) (hd : 0 ≤ d ∧ d ≤ 9)
    (he : 0 ≤ e ∧ e ≤ 6) (hf : 0 ≤ f ∧ f ≤ 9)
    (hd0 : D a b c d e f = 4) (hr : r ≤ 1/20)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hz : |z| ≤ r)
    (hu : |u| ≤ 2*r) (hv : |v| ≤ 2*r) (hw : |w| ≤ 2*r)
    (hm : 4 ≤ |D (a+x) (b+u) (c+y) (d+v) (e+z) (f+w)|) :
    -(8*r^2) ≤ (d-f)*x + (f-b)*y + (b-d)*z + (e-c)*u + (a-e)*v + (c-a)*w := by
  have hq := abs_le.mp (rectangle hx hy hz hu hv hw)
  have hs := mul_le_mul_of_nonneg_left hr ((abs_nonneg _).trans hx)
  have iden : D (a+x) (b+u) (c+y) (d+v) (e+z) (f+w) =
      D a b c d e f + ((d-f)*x + (f-b)*y + (b-d)*z + (e-c)*u + (a-e)*v + (c-a)*w)
      + D x u y v z w := by unfold D; ring
  rw [iden, hd0] at hm
  rcases le_abs.mp hm with h | h
  · linarith only [h, hq.2]
  · linarith only [h, hq.1, hs, hr, term hd hf hx, term hf hb hy, term hb hd hz,
      term he hc hu, term ha he hv, term hc ha hw]

/-- Exact dual certificates for the tangent cone. E is the common allowance
for the quadratic error. Rows 0–27 are contacts, rows 28–35 are walls. -/
private theorem cone (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h12 : -E ≤ (4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7)
    (h13 : -E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h14 : -E ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8)
    (h15 : -E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h16 : -E ≤ (6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4)
    (h17 : -E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h21 : -E ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9)
    (h22 : -E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : ∀ i, |x i| ≤ 12/5*E ∧ |y i| ≤ 24/5*E := by
  intro i
  fin_cases i
  · constructor
    · change |x 0| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (17/48) * h2 + (5/144) * h3 + (1/18) * h4 + (1/36) * h5 + (1/16) * h6 +
          (7/144) * h7 + (1/6) * h8 + (1/12) * h9 + (5/12) * h10 + (1/12) * h11 +
          (1/36) * h26 + (5/36) * h27 + (1/2) * h28 + (1/6) * h29 + (3/2) * h30 +
          (1/6) * h32 + (2/3) * h33 + (5/12) * h34 + (1/4) * h35 + (9/10) * he
      · linear_combination
          (101/612) * h0 + (55/612) * h1 + (5/51) * h3 + (26/153) * h6 + (101/612) * h8 +
          (347/1224) * h15 + (19/136) * h17 + (31/204) * h18 + (9/34) * h19 + (1/34) * h22 +
          (5/136) * h24 + (7/153) * h25 + (15/136) * h26 + (59/102) * h28 + (61/306) * h29 +
          (3/2) * h31 + (1/2) * h32 + (74/153) * h34 + (5/17) * h35 + (13/20) * he
    · change |y 0| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1) * h28 + (24/5) * he
      · linear_combination
          (121/796) * h0 + (527/16716) * h1 + (7361/22288) * h2 + (8341/66864) * h3 + (3501/22288) * h6 +
          (1/48) * h7 + (73/1194) * h8 + (407/2786) * h9 + (493/1194) * h10 + (43/4179) * h13 +
          (963/5572) * h17 + (5371/33432) * h18 + (1737/11144) * h19 + (235/2786) * h22 + (1/12) * h26 +
          (407/2786) * h27 + (2551/2786) * h30 + (2551/2786) * h31 + (814/1393) * h32 + (814/1393) * h33 +
          (3/4) * h34 + (1/4) * h35 + (51/20) * he
  · constructor
    · change |x 1| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (55/612) * h0 + (101/612) * h1 + (26/153) * h2 + (5/51) * h7 + (811/2448) * h8 +
          (31/272) * h9 + (25/204) * h10 + (37/136) * h11 + (101/612) * h15 + (1/136) * h18 +
          (1/136) * h20 + (37/612) * h24 + (5/136) * h25 + (15/136) * h27 + (61/306) * h28 +
          (59/102) * h29 + (3/2) * h30 + (1/2) * h33 + (5/17) * h34 + (74/153) * h35 +
          (13/20) * he
      · linear_combination
          (1/16) * h2 + (7/144) * h3 + (1/36) * h4 + (1/18) * h5 + (17/48) * h6 +
          (5/144) * h7 + (1/6) * h15 + (1/12) * h17 + (5/12) * h18 + (1/12) * h19 +
          (5/36) * h26 + (1/36) * h27 + (1/6) * h28 + (1/2) * h29 + (3/2) * h31 +
          (2/3) * h32 + (1/6) * h33 + (1/4) * h34 + (5/12) * h35 + (9/10) * he
    · change |y 1| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1) * h29 + (24/5) * he
      · linear_combination
          (7/318) * h0 + (1223/9540) * h1 + (109/848) * h2 + (1/48) * h3 + (181/19080) * h4 +
          (1567/4240) * h6 + (6169/38160) * h7 + (1199/6360) * h8 + (91/1060) * h9 + (239/1060) * h11 +
          (1097/6360) * h17 + (97/212) * h18 + (229/9540) * h20 + (463/6360) * h22 + (317/3180) * h26 +
          (1/12) * h27 + (1013/1060) * h30 + (1013/1060) * h31 + (577/1060) * h32 + (577/1060) * h33 +
          (1/4) * h34 + (3/4) * h35 + (51/20) * he
  · constructor
    · change |x 2| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1) * h30 + (12/5) * he
      · linear_combination
          (2/105) * h0 + (2/105) * h1 + (16/105) * h2 + (2/21) * h3 + (1/21) * h4 +
          (1/21) * h5 + (16/105) * h6 + (2/21) * h7 + (23/70) * h8 + (4/21) * h11 +
          (1/42) * h12 + (23/70) * h15 + (1/42) * h16 + (4/21) * h19 + (8/21) * h28 +
          (8/21) * h29 + (1) * h31 + (1/7) * h32 + (1/7) * h33 + (8/21) * h34 +
          (8/21) * h35 + (24/35) * he
    · change |y 2| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (134/417) * h0 + (3/139) * h1 + (109/834) * h2 + (245/1668) * h4 + (11/278) * h5 +
          (52/139) * h6 + (43/417) * h7 + (17/417) * h8 + (3/278) * h10 + (119/834) * h11 +
          (73/834) * h17 + (128/417) * h18 + (245/1668) * h23 + (53/417) * h26 + (5/3) * h28 +
          (311/417) * h30 + (311/417) * h31 + (245/417) * h32 + (245/417) * h33 + (2/3) * h35 +
          (14/5) * he
      · linear_combination
          (217/1158) * h1 + (217/772) * h2 + (217/2316) * h3 + (217/1737) * h6 + (553/2316) * h8 +
          (665/2316) * h9 + (370/579) * h10 + (5/772) * h14 + (485/1158) * h17 + (251/579) * h19 +
          (305/1158) * h22 + (95/2316) * h24 + (1805/6948) * h25 + (30/193) * h26 + (665/2316) * h27 +
          (1519/1737) * h29 + (770/579) * h30 + (770/579) * h31 + (665/579) * h32 + (665/579) * h33 +
          (2551/1737) * h34 + (235/579) * h35 + (2089/1930) * he
  · constructor
    · change |x 3| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (2/105) * h0 + (2/105) * h1 + (16/105) * h2 + (2/21) * h3 + (1/21) * h4 +
          (1/21) * h5 + (16/105) * h6 + (2/21) * h7 + (23/70) * h8 + (4/21) * h11 +
          (1/42) * h12 + (23/70) * h15 + (1/42) * h16 + (4/21) * h19 + (8/21) * h28 +
          (8/21) * h29 + (1) * h30 + (1/7) * h32 + (1/7) * h33 + (8/21) * h34 +
          (8/21) * h35 + (24/35) * he
      · linear_combination
          (1) * h31 + (12/5) * he
    · change |y 3| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (494/1491) * h1 + (403/994) * h2 + (403/2982) * h3 + (13/213) * h4 + (77/852) * h5 +
          (479/2982) * h6 + (103/1491) * h9 + (22/71) * h10 + (50/1491) * h13 + (23/994) * h17 +
          (23/1491) * h18 + (206/1491) * h19 + (577/5964) * h22 + (194/1491) * h27 + (5/3) * h29 +
          (1030/1491) * h30 + (1030/1491) * h31 + (958/1491) * h32 + (958/1491) * h33 + (2/3) * h34 +
          (14/5) * he
      · linear_combination
          (217/1158) * h0 + (217/1737) * h2 + (217/772) * h6 + (217/2316) * h7 + (485/1158) * h9 +
          (251/579) * h11 + (553/2316) * h15 + (665/2316) * h17 + (370/579) * h18 + (5/772) * h21 +
          (305/1158) * h23 + (1805/6948) * h24 + (95/2316) * h25 + (665/2316) * h26 + (30/193) * h27 +
          (1519/1737) * h28 + (770/579) * h30 + (770/579) * h31 + (665/579) * h32 + (665/579) * h33 +
          (235/579) * h34 + (2551/1737) * h35 + (2089/1930) * he
  · constructor
    · change |x 4| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (23/627) * h1 + (23/418) * h2 + (23/1254) * h3 + (179/2926) * h5 + (43/4389) * h7 +
          (188/4389) * h8 + (373/17556) * h9 + (257/1254) * h10 + (167/8778) * h13 + (67/8778) * h14 +
          (115/4389) * h17 + (46/4389) * h19 + (3/5852) * h22 + (263/17556) * h25 + (97/1254) * h26 +
          (373/17556) * h27 + (408/1463) * h29 + (1/2) * h30 + (5135/8778) * h32 + (373/4389) * h33 +
          (102/1463) * h34 + (306/1463) * h35 + (12966/7315) * he
      · linear_combination
          (64/529) * h0 + (316/23805) * h1 + (6392/71415) * h2 + (401/2645) * h6 + (887/23805) * h7 +
          (947/7935) * h9 + (1868/23805) * h11 + (2271/10580) * h15 + (287/2070) * h19 + (314/23805) * h20 +
          (13/460) * h23 + (1444/71415) * h24 + (11483/95220) * h25 + (1609/19044) * h27 + (39056/71415) * h28 +
          (3658/23805) * h30 + (31121/47610) * h31 + (1/2) * h33 + (9764/23805) * h34 + (9764/71415) * h35 +
          (1856/1587) * he
    · change |y 4| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (31/270) * h0 + (1/45) * h1 + (1/15) * h2 + (2/27) * h3 + (2/9) * h4 +
          (1/27) * h5 + (1/15) * h6 + (17/90) * h8 + (1/9) * h12 + (2/27) * h13 +
          (1/45) * h15 + (1) * h28 + (2/3) * h32 + (2/3) * h33 + (19/5) * he
      · linear_combination
          (7/135) * h0 + (49/270) * h1 + (7/45) * h2 + (7/45) * h6 + (749/4320) * h8 +
          (53/288) * h9 + (47/144) * h11 + (1099/4320) * h15 + (7/32) * h17 + (49/144) * h19 +
          (5/72) * h22 + (77/288) * h24 + (83/288) * h25 + (43/288) * h26 + (53/288) * h27 +
          (7/9) * h29 + (91/72) * h30 + (91/72) * h31 + (53/72) * h32 + (53/72) * h33 +
          (17/18) * h34 + (5/6) * h35 + (9/5) * he
  · constructor
    · change |x 5| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (316/23805) * h0 + (64/529) * h1 + (401/2645) * h2 + (887/23805) * h3 + (6392/71415) * h6 +
          (2271/10580) * h8 + (287/2070) * h11 + (314/23805) * h13 + (947/7935) * h17 + (1868/23805) * h19 +
          (13/460) * h22 + (11483/95220) * h24 + (1444/71415) * h25 + (1609/19044) * h26 + (39056/71415) * h29 +
          (31121/47610) * h30 + (3658/23805) * h31 + (1/2) * h32 + (9764/71415) * h34 + (9764/23805) * h35 +
          (1856/1587) * he
      · linear_combination
          (23/627) * h0 + (43/4389) * h3 + (179/2926) * h4 + (23/418) * h6 + (23/1254) * h7 +
          (115/4389) * h9 + (46/4389) * h11 + (188/4389) * h15 + (373/17556) * h17 + (257/1254) * h18 +
          (167/8778) * h20 + (67/8778) * h21 + (3/5852) * h23 + (263/17556) * h24 + (373/17556) * h26 +
          (97/1254) * h27 + (408/1463) * h28 + (1/2) * h31 + (373/4389) * h32 + (5135/8778) * h33 +
          (306/1463) * h34 + (102/1463) * h35 + (12966/7315) * he
    · change |y 5| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1/6) * h1 + (1/6) * h4 + (1/6) * h5 + (1/6) * h15 + (1/6) * h22 +
          (1/6) * h23 + (1) * h29 + (2/3) * h32 + (2/3) * h33 + (19/5) * he
      · linear_combination
          (49/270) * h0 + (7/135) * h1 + (7/45) * h2 + (7/45) * h6 + (1099/4320) * h8 +
          (7/32) * h9 + (49/144) * h11 + (749/4320) * h15 + (53/288) * h17 + (47/144) * h19 +
          (5/72) * h23 + (83/288) * h24 + (77/288) * h25 + (53/288) * h26 + (43/288) * h27 +
          (7/9) * h28 + (91/72) * h30 + (91/72) * h31 + (53/72) * h32 + (53/72) * h33 +
          (5/6) * h34 + (17/18) * h35 + (9/5) * he
  · constructor
    · change |x 6| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1) * h32 + (12/5) * he
      · linear_combination
          (23/174) * h0 + (13/174) * h1 + (3/29) * h2 + (3/58) * h4 + (4/29) * h6 +
          (9/58) * h9 + (9/58) * h11 + (19/174) * h13 + (5/58) * h17 + (2/29) * h19 +
          (1/87) * h20 + (15/116) * h24 + (15/58) * h25 + (11/348) * h26 + (35/174) * h27 +
          (17/29) * h28 + (5/29) * h29 + (4/29) * h30 + (4/29) * h31 + (1) * h33 +
          (14/29) * h34 + (8/29) * h35 + (201/290) * he
    · change |y 6| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (40/207) * h0 + (4/23) * h2 + (59/414) * h3 + (239/828) * h4 + (20/69) * h6 +
          (20/207) * h7 + (79/276) * h8 + (68/207) * h10 + (59/414) * h13 + (77/828) * h15 +
          (47/207) * h18 + (17/414) * h20 + (19/92) * h22 + (37/138) * h23 + (2/9) * h26 +
          (5/3) * h28 + (77/138) * h30 + (77/138) * h31 + (199/138) * h32 + (199/138) * h33 +
          (2/3) * h35 + (9/5) * he
      · linear_combination
          (11/90) * h0 + (16/45) * h1 + (43/135) * h2 + (37/90) * h6 + (1/18) * h7 +
          (7/60) * h8 + (13/36) * h9 + (43/90) * h11 + (11/18) * h17 + (26/45) * h19 +
          (38/135) * h24 + (91/180) * h25 + (1/9) * h26 + (13/36) * h27 + (13/135) * h28 +
          (74/45) * h29 + (5/3) * h30 + (5/3) * h31 + (13/9) * h32 + (13/9) * h33 +
          (26/15) * h34 + (136/135) * h35 + (2/15) * he
  · constructor
    · change |x 7| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (23/174) * h0 + (13/174) * h1 + (3/29) * h2 + (3/58) * h4 + (4/29) * h6 +
          (9/58) * h9 + (9/58) * h11 + (19/174) * h13 + (5/58) * h17 + (2/29) * h19 +
          (1/87) * h20 + (15/116) * h24 + (15/58) * h25 + (11/348) * h26 + (35/174) * h27 +
          (17/29) * h28 + (5/29) * h29 + (4/29) * h30 + (4/29) * h31 + (1) * h32 +
          (14/29) * h34 + (8/29) * h35 + (201/290) * he
      · linear_combination
          (1) * h33 + (12/5) * he
    · change |y 7| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (40/207) * h1 + (20/69) * h2 + (20/207) * h3 + (239/828) * h5 + (4/23) * h6 +
          (59/414) * h7 + (77/828) * h8 + (47/207) * h10 + (17/414) * h13 + (79/276) * h15 +
          (68/207) * h18 + (59/414) * h20 + (37/138) * h22 + (19/92) * h23 + (2/9) * h27 +
          (5/3) * h29 + (77/138) * h30 + (77/138) * h31 + (199/138) * h32 + (199/138) * h33 +
          (2/3) * h34 + (9/5) * he
      · linear_combination
          (16/45) * h0 + (11/90) * h1 + (43/135) * h2 + (37/90) * h6 + (1/18) * h7 +
          (11/18) * h9 + (26/45) * h11 + (7/60) * h15 + (13/36) * h17 + (43/90) * h19 +
          (233/540) * h24 + (16/45) * h25 + (13/36) * h26 + (1/9) * h27 + (202/135) * h28 +
          (11/45) * h29 + (5/3) * h30 + (5/3) * h31 + (13/9) * h32 + (13/9) * h33 +
          (14/15) * h34 + (244/135) * h35 + (2/15) * he
  · constructor
    · change |x 8| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (89/794) * h1 + (267/1588) * h2 + (89/1588) * h3 + (49/1588) * h5 + (43/794) * h6 +
          (195/3176) * h8 + (27/397) * h11 + (129/1588) * h13 + (245/1588) * h17 + (52/397) * h19 +
          (63/3176) * h22 + (69/794) * h24 + (48/397) * h25 + (99/794) * h26 + (224/397) * h29 +
          (153/1588) * h30 + (275/794) * h31 + (5/4) * h32 + (56/397) * h34 + (168/397) * h35 +
          (2244/1985) * he
      · linear_combination
          (89/794) * h0 + (43/794) * h2 + (49/1588) * h4 + (267/1588) * h6 + (89/1588) * h7 +
          (245/1588) * h9 + (52/397) * h11 + (195/3176) * h15 + (27/397) * h19 + (129/1588) * h20 +
          (63/3176) * h23 + (48/397) * h24 + (69/794) * h25 + (99/794) * h27 + (224/397) * h28 +
          (275/794) * h30 + (153/1588) * h31 + (5/4) * h33 + (168/397) * h34 + (56/397) * h35 +
          (2244/1985) * he
    · change |y 8| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (257/3780) * h0 + (307/3780) * h1 + (559/2520) * h2 + (5/56) * h3 + (5/126) * h4 +
          (73/315) * h6 + (5/63) * h7 + (271/1890) * h8 + (121/504) * h10 + (5/56) * h13 +
          (1243/15120) * h15 + (5/112) * h17 + (131/504) * h18 + (5/63) * h20 + (1/2) * h28 +
          (1/2) * h29 + (19/42) * h30 + (19/42) * h31 + (5/7) * h32 + (5/7) * h33 +
          (61/20) * he
      · linear_combination
          (1/9) * h0 + (1/9) * h1 + (4/27) * h2 + (7/36) * h6 + (1/36) * h7 +
          (2/9) * h9 + (2/9) * h11 + (2/9) * h17 + (2/9) * h19 + (5/27) * h24 +
          (2/9) * h25 + (2/9) * h26 + (2/9) * h27 + (10/27) * h28 + (4/9) * h29 +
          (2/3) * h30 + (2/3) * h31 + (8/9) * h32 + (8/9) * h33 + (8/9) * h34 +
          (25/27) * h35 + (37/15) * he
  · constructor
    · change |x 9| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1553/16200) * h0 + (913/16200) * h1 + (137/1350) * h2 + (7/216) * h5 + (1271/10800) * h6 +
          (49/2160) * h7 + (1553/16200) * h8 + (119/720) * h10 + (119/720) * h13 + (3847/64800) * h15 +
          (203/1440) * h17 + (133/2160) * h18 + (61/360) * h19 + (49/540) * h26 + (67/180) * h28 +
          (43/180) * h29 + (3/4) * h31 + (7/4) * h32 + (61/180) * h34 + (49/180) * h35 +
          (41/40) * he
      · linear_combination
          (3/16) * h0 + (49/528) * h1 + (1/8) * h2 + (49/528) * h4 + (37/198) * h6 +
          (13/44) * h9 + (71/264) * h11 + (25/264) * h15 + (1/528) * h19 + (1/528) * h20 +
          (2/11) * h24 + (1469/3168) * h25 + (409/1056) * h27 + (7/8) * h28 + (145/792) * h29 +
          (199/264) * h30 + (1/264) * h31 + (7/4) * h33 + (139/198) * h34 + (47/132) * h35 +
          (17/880) * he
    · change |y 9| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (121/597) * h0 + (527/12537) * h1 + (7361/16716) * h2 + (8341/50148) * h3 + (1167/5572) * h6 +
          (1/36) * h7 + (146/1791) * h8 + (814/4179) * h9 + (986/1791) * h10 + (172/12537) * h13 +
          (321/1393) * h17 + (5371/25074) * h18 + (579/2786) * h19 + (470/4179) * h22 + (1/9) * h26 +
          (814/4179) * h27 + (4/3) * h28 + (5102/4179) * h30 + (5102/4179) * h31 + (3256/4179) * h32 +
          (3256/4179) * h33 + (1/3) * h35 + (9/5) * he
      · linear_combination
          (1) * h34 + (24/5) * he
  · constructor
    · change |x 10| ≤ 12/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (49/528) * h0 + (3/16) * h1 + (37/198) * h2 + (49/528) * h5 + (1/8) * h6 +
          (25/264) * h8 + (1/528) * h11 + (1/528) * h13 + (13/44) * h17 + (71/264) * h19 +
          (1469/3168) * h24 + (2/11) * h25 + (409/1056) * h26 + (145/792) * h28 + (7/8) * h29 +
          (1/264) * h30 + (199/264) * h31 + (7/4) * h32 + (47/132) * h34 + (139/198) * h35 +
          (17/880) * he
      · linear_combination
          (913/16200) * h0 + (1553/16200) * h1 + (1271/10800) * h2 + (49/2160) * h3 + (7/216) * h4 +
          (137/1350) * h6 + (3847/64800) * h8 + (203/1440) * h9 + (133/2160) * h10 + (61/360) * h11 +
          (1553/16200) * h15 + (119/720) * h18 + (119/720) * h20 + (49/540) * h27 + (43/180) * h28 +
          (67/180) * h29 + (3/4) * h30 + (7/4) * h33 + (49/180) * h34 + (61/180) * h35 +
          (41/40) * he
    · change |y 10| ≤ 24/5*E
      apply abs_le.mpr
      constructor
      · linear_combination
          (1/18) * h0 + (7/36) * h1 + (1/6) * h2 + (23/48) * h6 + (3/16) * h7 +
          (101/576) * h8 + (9/64) * h9 + (7/48) * h10 + (7/32) * h11 + (13/144) * h15 +
          (3/16) * h17 + (55/96) * h18 + (1/32) * h20 + (1/24) * h25 + (3/16) * h26 +
          (1/8) * h27 + (4/3) * h29 + (5/4) * h30 + (5/4) * h31 + (3/4) * h32 +
          (3/4) * h33 + (1/3) * h34 + (9/5) * he
      · linear_combination
          (1) * h35 + (24/5) * he

noncomputable def X (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 6
  | 4 => 2
  | 5 => 4
  | 6 => 0
  | 7 => 6
  | 8 => 3
  | 9 => 1
  | _ => 5

noncomputable def Y (i : Fin 11) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | 6 => 6
  | 7 => 6
  | 8 => 7
  | 9 => 9
  | _ => 9

def InBox (a b : Fin 11 → ℝ) : Prop :=
  ∀ i, (0 ≤ a i ∧ a i ≤ 6) ∧ (0 ≤ b i ∧ b i ≤ 9)

def Competitive (a b : Fin 11 → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    4 ≤ |D (a i) (b i) (a j) (b j) (a k) (b k)|

private theorem from_rows (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (row : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
      D (X i) (Y i) (X j) (Y j) (X k) (Y k) = 4 →
      -E ≤ (Y j-Y k)*x i + (Y k-Y i)*x j + (Y i-Y j)*x k +
        (X k-X j)*y i + (X i-X k)*y j + (X j-X i)*y k) :
    ∀ i, |x i| ≤ 12/5*E ∧ |y i| ≤ 24/5*E := by
  apply cone x y E he
  · exact row 0 1 2 (by decide) (by decide) (by decide)
      (by change D 2 0 4 0 0 2 = 4; norm_num [D])
  · exact row 0 1 3 (by decide) (by decide) (by decide)
      (by change D 2 0 4 0 6 2 = 4; norm_num [D])
  · exact row 0 8 4 (by decide) (by decide) (by decide)
      (by change D 2 0 3 7 2 4 = 4; norm_num [D])
  · exact row 0 4 9 (by decide) (by decide) (by decide)
      (by change D 2 0 2 4 1 9 = 4; norm_num [D])
  · exact row 0 7 5 (by decide) (by decide) (by decide)
      (by change D 2 0 6 6 4 4 = 4; norm_num [D])
  · exact row 1 4 6 (by decide) (by decide) (by decide)
      (by change D 4 0 2 4 0 6 = 4; norm_num [D])
  · exact row 1 5 8 (by decide) (by decide) (by decide)
      (by change D 4 0 4 4 3 7 = 4; norm_num [D])
  · exact row 1 10 5 (by decide) (by decide) (by decide)
      (by change D 4 0 5 9 4 4 = 4; norm_num [D])
  · exact row 2 5 4 (by decide) (by decide) (by decide)
      (by change D 0 2 4 4 2 4 = 4; norm_num [D])
  · exact row 2 7 4 (by decide) (by decide) (by decide)
      (by change D 0 2 6 6 2 4 = 4; norm_num [D])
  · exact row 2 4 8 (by decide) (by decide) (by decide)
      (by change D 0 2 2 4 3 7 = 4; norm_num [D])
  · exact row 2 4 10 (by decide) (by decide) (by decide)
      (by change D 0 2 2 4 5 9 = 4; norm_num [D])
  · exact row 2 5 7 (by decide) (by decide) (by decide)
      (by change D 0 2 4 4 6 6 = 4; norm_num [D])
  · exact row 2 9 6 (by decide) (by decide) (by decide)
      (by change D 0 2 1 9 0 6 = 4; norm_num [D])
  · exact row 2 10 8 (by decide) (by decide) (by decide)
      (by change D 0 2 5 9 3 7 = 4; norm_num [D])
  · exact row 3 5 4 (by decide) (by decide) (by decide)
      (by change D 6 2 4 4 2 4 = 4; norm_num [D])
  · exact row 3 6 4 (by decide) (by decide) (by decide)
      (by change D 6 2 0 6 2 4 = 4; norm_num [D])
  · exact row 3 5 6 (by decide) (by decide) (by decide)
      (by change D 6 2 4 4 0 6 = 4; norm_num [D])
  · exact row 3 8 5 (by decide) (by decide) (by decide)
      (by change D 6 2 3 7 4 4 = 4; norm_num [D])
  · exact row 3 9 5 (by decide) (by decide) (by decide)
      (by change D 6 2 1 9 4 4 = 4; norm_num [D])
  · exact row 3 7 10 (by decide) (by decide) (by decide)
      (by change D 6 2 6 6 5 9 = 4; norm_num [D])
  · exact row 3 8 9 (by decide) (by decide) (by decide)
      (by change D 6 2 3 7 1 9 = 4; norm_num [D])
  · exact row 4 5 6 (by decide) (by decide) (by decide)
      (by change D 2 4 4 4 0 6 = 4; norm_num [D])
  · exact row 4 5 7 (by decide) (by decide) (by decide)
      (by change D 2 4 4 4 6 6 = 4; norm_num [D])
  · exact row 4 10 8 (by decide) (by decide) (by decide)
      (by change D 2 4 5 9 3 7 = 4; norm_num [D])
  · exact row 5 8 9 (by decide) (by decide) (by decide)
      (by change D 4 4 3 7 1 9 = 4; norm_num [D])
  · exact row 6 8 10 (by decide) (by decide) (by decide)
      (by change D 0 6 3 7 5 9 = 4; norm_num [D])
  · exact row 7 9 8 (by decide) (by decide) (by decide)
      (by change D 6 6 1 9 3 7 = 4; norm_num [D])
  · have h : 0 ≤ 0 + y 0 := (hb 0).2.1
    linarith only [h]
  · have h : 0 ≤ 0 + y 1 := (hb 1).2.1
    linarith only [h]
  · have h : 0 ≤ 0 + x 2 := (hb 2).1.1
    linarith only [h]
  · have h : 6 + x 3 ≤ 6 := (hb 3).1.2
    linarith only [h]
  · have h : 0 ≤ 0 + x 6 := (hb 6).1.1
    linarith only [h]
  · have h : 6 + x 7 ≤ 6 := (hb 7).1.2
    linarith only [h]
  · have h : 9 + y 9 ≤ 9 := (hb 9).2.2
    linarith only [h]
  · have h : 9 + y 10 ≤ 9 := (hb 10).2.2
    linarith only [h]

private theorem shrink (x y : Fin 11 → ℝ) (r : ℝ) (hr : r ≤ 1/20)
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ 2*r)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hm : Competitive (fun i => X i + x i) (fun i => Y i + y i)) :
    ∀ i, |x i| ≤ 12/5*(8*r^2) ∧ |y i| ≤ 24/5*(8*r^2) := by
  have bound : InBox X Y := by
    intro i
    fin_cases i
    · change (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 6) ∧ (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (4 : ℝ) ∧ (4 : ℝ) ≤ 6) ∧ (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 6) ∧ (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (6 : ℝ) ∧ (6 : ℝ) ≤ 6) ∧ (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (2 : ℝ) ∧ (2 : ℝ) ≤ 6) ∧ (0 ≤ (4 : ℝ) ∧ (4 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (4 : ℝ) ∧ (4 : ℝ) ≤ 6) ∧ (0 ≤ (4 : ℝ) ∧ (4 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 6) ∧ (0 ≤ (6 : ℝ) ∧ (6 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (6 : ℝ) ∧ (6 : ℝ) ≤ 6) ∧ (0 ≤ (6 : ℝ) ∧ (6 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (3 : ℝ) ∧ (3 : ℝ) ≤ 6) ∧ (0 ≤ (7 : ℝ) ∧ (7 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 6) ∧ (0 ≤ (9 : ℝ) ∧ (9 : ℝ) ≤ 9)
      norm_num
    · change (0 ≤ (5 : ℝ) ∧ (5 : ℝ) ≤ 6) ∧ (0 ≤ (9 : ℝ) ∧ (9 : ℝ) ≤ 9)
      norm_num
  have row (i j k : Fin 11) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : D (X i) (Y i) (X j) (Y j) (X k) (Y k) = 4) :=
    contact (bound i).1 (bound i).2 (bound j).1 (bound j).2 (bound k).1 (bound k).2
      h hr (hx i) (hx j) (hx k) (hy i) (hy j) (hy k) (hm i j k hij hik hjk)
  exact from_rows x y (8*r^2) (mul_nonneg (by norm_num) (sq_nonneg _)) hb row

/-- A global restriction using just the 28 oriented contacts. The other
projection is unrestricted within the rectangle. Here x and y are offsets. -/
theorem strip_rigidity (x y : Fin 11 → ℝ)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hs : ∀ i j k, D (X i) (Y i) (X j) (Y j) (X k) (Y k) = 4 →
      4 ≤ D (X i+x i) (Y i+y i) (X j+x j) (Y j+y j) (X k+x k) (Y k+y k))
    (near : (∀ i, |x i| ≤ 1/20) ∨ (∀ i, |y i| ≤ 1/10)) :
    ∀ i, x i = 0 ∧ y i = 0 := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    ⟨0, Finset.mem_univ _⟩
  let r := |x p|
  let s := |y q|
  have hr : 0 ≤ r := abs_nonneg _
  have ht : 0 ≤ s := abs_nonneg _
  have hx (i) : |x i| ≤ r := hp i (Finset.mem_univ _)
  have hy (i) : |y i| ≤ s := hq i (Finset.mem_univ _)
  have g : ∀ i, |x i| ≤ 12/5*(4*r*s) ∧ |y i| ≤ 24/5*(4*r*s) := by
    apply from_rows x y (4*r*s) (mul_nonneg (mul_nonneg (by norm_num) hr) ht) hb
    intro i j k _ _ _ hd
    have h₁ := hs i j k hd
    have h₂ := (abs_le.mp (rectangle (hx i) (hx j) (hx k) (hy i) (hy j) (hy k))).2
    unfold D at hd h₁ h₂
    linarith only [hd, h₁, h₂]
  have hz : 4*r*s = 0 := by
    rcases near with h | h
    · have h₁ : r ≤ 1/20 := h p
      have h₂ : s ≤ 24/5*(4*r*s) := (g q).2
      have : s = 0 := by linarith only [ht, h₂, mul_le_mul_of_nonneg_right h₁ ht]
      rw [this, mul_zero]
    · have h₁ : s ≤ 1/10 := h q
      have h₂ : r ≤ 12/5*(4*r*s) := (g p).1
      have : r = 0 := by linarith only [hr, h₂, mul_le_mul_of_nonneg_left h₁ hr]
      rw [this, mul_zero, zero_mul]
  intro i
  have h := g i
  rw [hz, mul_zero, mul_zero] at h
  exact ⟨abs_eq_zero.mp (le_antisymm h.1 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h.2 (abs_nonneg _))⟩

#print axioms strip_rigidity

/-- An arbitrary labelled eleven-point competitor in the indicated closed
box must coincide pointwise with Goldberg. No incidence or symmetry premise. -/
theorem local_rigidity (a b : Fin 11 → ℝ) (hb : InBox a b) (hm : Competitive a b)
    (ha : ∀ i, |a i - X i| ≤ 1/20) (hc : ∀ i, |b i - Y i| ≤ 1/10) :
    a = X ∧ b = Y := by
  let x := fun i => a i - X i
  let y := fun i => b i - Y i
  let m := fun i => max |x i| (|y i| / 2)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ m ⟨0, Finset.mem_univ _⟩
  let r := m j
  have hr : r ≤ 1/20 := max_le (ha j) (by
    change |b j - Y j| / 2 ≤ 1/20
    linarith only [hc j])
  have hx (i) : |x i| ≤ r := (le_max_left _ _).trans (hj i (Finset.mem_univ i))
  have hy (i) : |y i| ≤ 2*r := by
    have ht : |y i| / 2 ≤ r := (le_max_right _ _).trans (hj i (Finset.mem_univ i))
    linarith only [ht]
  have ex : (fun i => X i + x i) = a := by funext i; dsimp [x]; ring
  have ey : (fun i => Y i + y i) = b := by funext i; dsimp [y]; ring
  have g := shrink x y r hr hx hy (by rw [ex, ey]; exact hb) (by rw [ex, ey]; exact hm) j
  have ht : r ≤ 12/5*(8*r^2) := max_le g.1 (by linarith only [g.2])
  have hn : 0 ≤ r := (abs_nonneg _).trans (hx j)
  have h0 : r = 0 := by linarith only [ht, hn, mul_le_mul_of_nonneg_left hr hn]
  constructor
  · funext i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((hx i).trans h0.le) (abs_nonneg _)))
  · funext i
    have h : |y i| ≤ 0 := by linarith only [hy i, h0]
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

#print axioms local_rigidity

/-- Area in the original unit square. -/
noncomputable def area (a b : Fin 11 → ℝ) (i j k : Fin 11) : ℝ :=
  |D (a i) (b i) (a j) (b j) (a k) (b k)| / 2

private theorem scaling (a b : Fin 11 → ℝ) (i j k : Fin 11) :
    |D (6*a i) (9*b i) (6*a j) (9*b j) (6*a k) (9*b k)| = 108 * area a b i j k := by
  have hh : D (6*a i) (9*b i) (6*a j) (9*b j) (6*a k) (9*b k) =
      54 * D (a i) (b i) (a j) (b j) (a k) (b k) := by unfold D; ring
  unfold area
  rw [hh, abs_mul, abs_of_pos (show (0:ℝ) < 54 by norm_num)]
  ring

/-- Equality is rigid, even allowing all the coordinates to vary. -/
theorem unit_square_rigidity (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (competitor : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (near : ∀ i, |a i - X i / 6| ≤ 1/120 ∧ |b i - Y i / 9| ≤ 1/90) :
    ∀ i, a i = X i / 6 ∧ b i = Y i / 9 := by
  have hb : InBox (fun i => 6*a i) (fun i => 9*b i) := by
    intro i
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := box i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm : Competitive (fun i => 6*a i) (fun i => 9*b i) := by
    intro i j k hij hik hjk
    rw [scaling]
    linarith only [competitor i j k hij hik hjk]
  have hx (i) : |6*a i - X i| ≤ 1/20 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).1
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hy (i) : |9*b i - Y i| ≤ 1/10 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).2
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  obtain ⟨h, g⟩ := local_rigidity _ _ hb hm hx hy
  intro i
  have h₁ : 6*a i = X i := congrFun h i
  have h₂ : 9*b i = Y i := congrFun g i
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

#print axioms unit_square_rigidity

private def ix (i : Fin 11) : ℤ :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 6
  | 4 => 2
  | 5 => 4
  | 6 => 0
  | 7 => 6
  | 8 => 3
  | 9 => 1
  | _ => 5

private def iy (i : Fin 11) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 4
  | 6 => 6
  | 7 => 6
  | 8 => 7
  | 9 => 9
  | _ => 9

private def idet (i j k : Fin 11) : ℤ :=
  (ix j - ix i)*(iy k - iy i) - (ix k - ix i)*(iy j - iy i)

private theorem discrete : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
    4 ≤ idet i j k ∨ idet i j k ≤ -4 := by
  decide +kernel

private theorem coords (i : Fin 11) : X i = (ix i : ℝ) ∧ Y i = (iy i : ℝ) := by
  fin_cases i
  · change (2 : ℝ) = ((2 : ℤ) : ℝ) ∧ (0 : ℝ) = ((0 : ℤ) : ℝ)
    norm_num
  · change (4 : ℝ) = ((4 : ℤ) : ℝ) ∧ (0 : ℝ) = ((0 : ℤ) : ℝ)
    norm_num
  · change (0 : ℝ) = ((0 : ℤ) : ℝ) ∧ (2 : ℝ) = ((2 : ℤ) : ℝ)
    norm_num
  · change (6 : ℝ) = ((6 : ℤ) : ℝ) ∧ (2 : ℝ) = ((2 : ℤ) : ℝ)
    norm_num
  · change (2 : ℝ) = ((2 : ℤ) : ℝ) ∧ (4 : ℝ) = ((4 : ℤ) : ℝ)
    norm_num
  · change (4 : ℝ) = ((4 : ℤ) : ℝ) ∧ (4 : ℝ) = ((4 : ℤ) : ℝ)
    norm_num
  · change (0 : ℝ) = ((0 : ℤ) : ℝ) ∧ (6 : ℝ) = ((6 : ℤ) : ℝ)
    norm_num
  · change (6 : ℝ) = ((6 : ℤ) : ℝ) ∧ (6 : ℝ) = ((6 : ℤ) : ℝ)
    norm_num
  · change (3 : ℝ) = ((3 : ℤ) : ℝ) ∧ (7 : ℝ) = ((7 : ℤ) : ℝ)
    norm_num
  · change (1 : ℝ) = ((1 : ℤ) : ℝ) ∧ (9 : ℝ) = ((9 : ℤ) : ℝ)
    norm_num
  · change (5 : ℝ) = ((5 : ℤ) : ℝ) ∧ (9 : ℝ) = ((9 : ℤ) : ℝ)
    norm_num

/-- The minimum is attained, and every distinct triple meets the bound. -/
theorem unit_square_goldberg :
    let a := fun i => X i / 6
    let b := fun i => Y i / 9
    (∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1)) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k) ∧
    area a b 0 1 2 = 1/27 := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : ∀ j, (0 ≤ ix j ∧ ix j ≤ 6) ∧ (0 ≤ iy j ∧ iy j ≤ 9) := by decide +kernel
    have h : (0 ≤ (ix i : ℝ) ∧ (ix i : ℝ) ≤ 6) ∧ (0 ≤ (iy i : ℝ) ∧ (iy i : ℝ) ≤ 9) := by
      exact_mod_cast hi i
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
    dsimp [a, b]
    rw [(coords i).1, (coords i).2]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro i j k hij hik hjk
    have h : 4 ≤ (idet i j k : ℝ) ∨ (idet i j k : ℝ) ≤ -4 := by
      exact_mod_cast discrete i j k hij hik hjk
    have ha : 4 ≤ |(idet i j k : ℝ)| := by
      apply le_abs.mpr
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have ht : D (a i) (b i) (a j) (b j) (a k) (b k) = (idet i j k : ℝ) / 54 := by
      dsimp [D, a, b, idet]
      rw [(coords i).1, (coords i).2, (coords j).1, (coords j).2, (coords k).1, (coords k).2]
      push_cast
      ring
    unfold area
    rw [ht, abs_div, abs_of_pos (show (0:ℝ) < 54 by norm_num)]
    linarith only [ha]
  · change |D (2/6) (0/9) (4/6) (0/9) (0/6) (2/9)| / 2 = 1/27
    norm_num [D]

#print axioms unit_square_goldberg

/-- The three cyclic coordinate differences have total variation at most twice
the side length, even when the three vertices are not ordered. -/
private theorem stability_variation {a b c w : ℝ}
    (ha : 0 ≤ a ∧ a ≤ w) (hb : 0 ≤ b ∧ b ≤ w) (hc : 0 ≤ c ∧ c ≤ w) :
    |a-b| + |b-c| + |c-a| ≤ 2*w := by
  have h (z : ℝ) (hz : 0 ≤ z ∧ z ≤ w) : |z-w/2| ≤ w/2 :=
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ht := variation (h a ha) (h b hb) (h c hc)
  rwa [show a-w/2-(b-w/2) = a-b by ring,
    show b-w/2-(c-w/2) = b-c by ring,
    show c-w/2-(a-w/2) = c-a by ring,
    show 4*(w/2) = 2*w by ring] at ht

private theorem stability_linear {a b c x y z W R : ℝ}
    (ha : 0 ≤ a ∧ a ≤ W) (hb : 0 ≤ b ∧ b ≤ W) (hc : 0 ≤ c ∧ c ≤ W)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    -(2*W*R) ≤ (a-b)*x + (b-c)*y + (c-a)*z := by
  have h (v t : ℝ) (ht : |t| ≤ R) : -(|v| * R) ≤ v*t := by
    have hvt : |v*t| ≤ |v| * R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    exact (abs_le.mp hvt).1
  have h₁ := h (a-b) x hx
  have h₂ := h (b-c) y hy
  have h₃ := h (c-a) z hz
  have h₄ := mul_le_mul_of_nonneg_right (stability_variation ha hb hc)
    ((abs_nonneg x).trans hx)
  linarith only [h₁,h₂,h₃,h₄]

/-- An unsigned near-optimal competitor obeys a coordinate-wise stability
estimate. In the scaled 6-by-9 rectangle, the deficit is measured in
determinant units (108 times unit-square area units). -/
theorem anisotropic_stability (x y : Fin 11 → ℝ) (r s δ : ℝ)
    (hδ : 0 ≤ δ)
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ s)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      4 - δ ≤ |D (X i+x i) (Y i+y i) (X j+x j) (Y j+y j) (X k+x k) (Y k+y k)|)
    (orientation : 18*r + 12*s + 4*r*s + δ < 8) :
    ∀ i, |x i| ≤ 12/5*(δ+4*r*s) ∧ |y i| ≤ 24/5*(δ+4*r*s) := by
  have hr : 0 ≤ r := (abs_nonneg (x 0)).trans (hx 0)
  have hs : 0 ≤ s := (abs_nonneg (y 0)).trans (hy 0)
  have bound (i : Fin 11) : (0 ≤ X i ∧ X i ≤ 6) ∧ (0 ≤ Y i ∧ Y i ≤ 9) := by
    have hi : ∀ j, (0 ≤ ix j ∧ ix j ≤ 6) ∧ (0 ≤ iy j ∧ iy j ≤ 9) := by decide +kernel
    rw [(coords i).1, (coords i).2]
    exact_mod_cast hi i
  apply from_rows x y (δ+4*r*s) (add_nonneg hδ (mul_nonneg (mul_nonneg (by norm_num) hr) hs)) hb
  intro i j k hij hik hjk hd
  have h₁ := stability_linear (bound j).2 (bound k).2 (bound i).2 (hx i) (hy := hx j) (hz := hx k)
  have h₂ := stability_linear (bound k).1 (bound j).1 (bound i).1 (hy i) (hy := hy k) (hz := hy j)
  have hq := abs_le.mp (rectangle (hx i) (hx j) (hx k) (hy i) (hy j) (hy k))
  have he := hm i j k hij hik hjk
  have hid : D (X i+x i) (Y i+y i) (X j+x j) (Y j+y j) (X k+x k) (Y k+y k) =
      4 + ((Y j-Y k)*x i + (Y k-Y i)*x j + (Y i-Y j)*x k +
        (X k-X j)*y i + (X i-X k)*y j + (X j-X i)*y k) +
      D (x i) (y i) (x j) (y j) (x k) (y k) := by
    rw [← hd]
    unfold D
    ring
  rw [hid] at he
  rcases le_abs.mp he with h | h
  · linarith only [h,hq.2]
  · exfalso
    linarith only [h,hq.1,h₁,h₂,orientation]

/-- Unconditional anisotropic exclusion with no orientation premise. The short
axis can be horizontal or vertical; the orientation inequality couples the sizes. -/
theorem anisotropic_rigidity (x y : Fin 11 → ℝ) (r s : ℝ)
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ s)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hm : Competitive (fun i => X i + x i) (fun i => Y i + y i))
    (orientation : 18*r + 12*s + 4*r*s < 8)
    (contract : r < 5/96 ∨ s < 5/48) : ∀ i, x i = 0 ∧ y i = 0 := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    ⟨0, Finset.mem_univ _⟩
  let R := |x p|
  let S := |y q|
  have hR : 0 ≤ R := abs_nonneg _
  have hS : 0 ≤ S := abs_nonneg _
  have hrr : R ≤ r := hx p
  have hss : S ≤ s := hy q
  have hprod := mul_le_mul hrr hss hS (hR.trans hrr)
  have ho : 18*R+12*S+4*R*S+0 < 8 := by linarith only [hrr,hss,hprod,orientation]
  have hg := anisotropic_stability x y R S 0 le_rfl
    (fun i => hp i (Finset.mem_univ _)) (fun i => hq i (Finset.mem_univ _)) hb
    (by simpa only [sub_zero] using (show ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      4 ≤ |D (X i+x i) (Y i+y i) (X j+x j) (Y j+y j) (X k+x k) (Y k+y k)| from hm)) ho
  have hz : (4*R*S) = 0 := by
    rcases contract with hc | hc
    · have hRc : R < 5/96 := hrr.trans_lt hc
      have hSc : S ≤ 24/5*(0+4*R*S) := (hg q).2
      by_contra h
      have hs' : 0 < S := lt_of_le_of_ne hS (fun h' => h (by rw [← h', mul_zero]))
      have hs'' := mul_lt_mul_of_pos_right hRc hs'
      linarith only [hSc,hs'']
    · have hSc : S < 5/48 := hss.trans_lt hc
      have hRc : R ≤ 12/5*(0+4*R*S) := (hg p).1
      by_contra h
      have hr' : 0 < R := lt_of_le_of_ne hR (fun h' => h (by simp [← h']))
      have hr'' := mul_lt_mul_of_pos_left hSc hr'
      linarith only [hRc,hr'']
  intro i
  have h := hg i
  rw [hz, add_zero, mul_zero, mul_zero] at h
  exact ⟨abs_eq_zero.mp (le_antisymm h.1 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h.2 (abs_nonneg _))⟩

#print axioms anisotropic_stability
#print axioms anisotropic_rigidity

/-- In the unit square, either displayed anisotropic box excludes every
non-Goldberg competitor. The widths are 5 times and 20/3 times the old
one-axis tolerance, respectively. -/
theorem unit_square_anisotropic_rigidity (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (competitor : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (near : (∀ i, |a i - X i / 6| ≤ 1/120 ∧ |b i - Y i / 9| ≤ 1/18) ∨
      (∀ i, |a i - X i / 6| ≤ 1/18 ∧ |b i - Y i / 9| ≤ 1/90)) :
    ∀ i, a i = X i / 6 ∧ b i = Y i / 9 := by
  let x (i : Fin 11) := 6*a i - X i
  let y (i : Fin 11) := 9*b i - Y i
  have ex (i) : X i + x i = 6*a i := by dsimp [x]; ring
  have ey (i) : Y i + y i = 9*b i := by dsimp [y]; ring
  have hb : InBox (fun i => X i + x i) (fun i => Y i + y i) := by
    intro i
    dsimp only
    rw [ex i, ey i]
    obtain ⟨⟨ha, ha'⟩, ⟨hc, hc'⟩⟩ := box i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm : Competitive (fun i => X i + x i) (fun i => Y i + y i) := by
    intro i j k hij hik hjk
    dsimp only
    rw [ex i,ey i,ex j,ey j,ex k,ey k,scaling]
    linarith only [competitor i j k hij hik hjk]
  have hx (i : Fin 11) (t : ℝ) (ht : |a i - X i / 6| ≤ t) : |x i| ≤ 6*t := by
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    dsimp [x]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hy (i : Fin 11) (t : ℝ) (ht : |b i - Y i / 9| ≤ t) : |y i| ≤ 9*t := by
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    dsimp [y]
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have h : ∀ i, x i = 0 ∧ y i = 0 := by
    rcases near with hn | hn
    · apply anisotropic_rigidity x y (1/20) (1/2) _ _ hb hm (by norm_num)
        (Or.inl (by norm_num))
      · intro i; have hi := hx i _ (hn i).1; norm_num at hi ⊢; exact hi
      · intro i; have hi := hy i _ (hn i).2; norm_num at hi ⊢; exact hi
    · apply anisotropic_rigidity x y (1/3) (1/10) _ _ hb hm (by norm_num)
        (Or.inr (by norm_num))
      · intro i; have hi := hx i _ (hn i).1; norm_num at hi ⊢; exact hi
      · intro i; have hi := hy i _ (hn i).2; norm_num at hi ⊢; exact hi
  intro i
  obtain ⟨h₁,h₂⟩ := h i
  dsimp [x,y] at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

#print axioms unit_square_anisotropic_rigidity

end ProofAtlas500.Heilbronn
