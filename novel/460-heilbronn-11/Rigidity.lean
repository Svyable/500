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

private theorem goldBox : InBox X Y := by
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

private theorem shrink (x y : Fin 11 → ℝ) (r : ℝ) (hr : r ≤ 1/20)
    (hx : ∀ i, |x i| ≤ r) (hy : ∀ i, |y i| ≤ 2*r)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hm : Competitive (fun i => X i + x i) (fun i => Y i + y i)) :
    ∀ i, |x i| ≤ 12/5*(8*r^2) ∧ |y i| ≤ 24/5*(8*r^2) := by
  have bound := goldBox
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

/-! Quantitative isolation on a cross in the space of projection errors.

In the 6 by 9 normalization, replacing one projection at a time costs
at most 18R + 12S in determinant units. Center the unchanged projection
in each step. This avoids a quadratic loss in the orientation test.
Only one projection needs to be small for the subsequent contraction.
-/

private theorem centerBound {v t : ℝ} (h : 0 ≤ v ∧ v ≤ t) :
    |v - t/2| ≤ t/2 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A near optimum with determinant deficit δ has linear displacement
bounds, including for unsigned contacts. Each contact can choose
its own translation, radii and thin direction. The exact case is δ = 0. -/
theorem contact_stability (a b : Fin 11 → ℝ) (δ : ℝ)
    (hb : InBox a b) (hd : 0 ≤ δ)
    (hm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      4 - δ ≤ |D (a i) (b i) (a j) (b j) (a k) (b k)|)
    (localBox : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
      D (X i) (Y i) (X j) (Y j) (X k) (Y k) = 4 →
      ∃ c d R S : ℝ, 18*R + 12*S + δ < 8 ∧ (R ≤ 1/20 ∨ S ≤ 1/10) ∧
        |a i - X i - c| ≤ R ∧ |a j - X j - c| ≤ R ∧ |a k - X k - c| ≤ R ∧
        |b i - Y i - d| ≤ S ∧ |b j - Y j - d| ≤ S ∧ |b k - Y k - d| ≤ S) :
    ∀ i, |a i - X i| ≤ 60*δ ∧ |b i - Y i| ≤ 120*δ := by
  let x := fun i => a i - X i
  let y := fun i => b i - Y i
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨0, Finset.mem_univ _⟩
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    ⟨0, Finset.mem_univ _⟩
  let r := |x p|
  let s := |y q|
  have hr : 0 ≤ r := abs_nonneg _
  have ht : 0 ≤ s := abs_nonneg _
  have ux (i) : |x i| ≤ r := hp i (Finset.mem_univ _)
  have uy (i) : |y i| ≤ s := hq i (Finset.mem_univ _)
  have ex : (fun i => X i + x i) = a := by funext i; dsimp [x]; ring
  have ey : (fun i => Y i + y i) = b := by funext i; dsimp [y]; ring
  let E := δ + max (s/5) (2*r/5)
  have he : 0 ≤ E := add_nonneg hd (le_max_of_le_left (div_nonneg ht (by norm_num)))
  have g : ∀ i, |x i| ≤ 12/5*E ∧ |y i| ≤ 24/5*E := by
    apply from_rows x y E he (by rw [ex, ey]; exact hb)
    intro i j k hij hik hjk hD
    obtain ⟨c, d, R, S, budget, thin, xi, xj, xk, yi, yj, yk⟩ :=
      localBox i j k hij hik hjk hD
    have pos : 4 - δ ≤ D (a i) (b i) (a j) (b j) (a k) (b k) := by
      rcases le_abs.mp (hm i j k hij hik hjk) with h | h
      · exact h
      · have u := (abs_le.mp (rectangle xi xj xk
          (centerBound (hb i).2) (centerBound (hb j).2) (centerBound (hb k).2))).1
        have v := (abs_le.mp (rectangle (centerBound (goldBox i).1)
          (centerBound (goldBox j).1) (centerBound (goldBox k).1)
          yi yj yk)).1
        unfold D at h hD u v
        linarith only [h, hD, u, v, budget]
    have w : D (x i) (y i) (x j) (y j) (x k) (y k) ≤ E - δ := by
      unfold E D
      rcases thin with t | t
      · have h := (abs_le.mp (rectangle xi xj xk (uy i) (uy j) (uy k))).2
        unfold D at h
        dsimp only [x]
        linarith only [h, mul_le_mul_of_nonneg_right t ht, le_max_left (s/5) (2*r/5)]
      · have h := (abs_le.mp (rectangle (ux i) (ux j) (ux k) yi yj yk)).2
        unfold D at h
        dsimp only [y]
        linarith only [h, mul_le_mul_of_nonneg_left t hr, le_max_right (s/5) (2*r/5)]
    unfold D at pos hD w
    dsimp only [x, y] at w ⊢
    linarith only [pos, hD, w]
  have small : E ≤ 25*δ := by
    have m : max (s/5) (2*r/5) ≤ 24/25*E := by
      have u : s ≤ 24/5*E := (g q).2
      have v : r ≤ 12/5*E := (g p).1
      exact max_le (by linarith only [u]) (by linarith only [v])
    unfold E at m ⊢
    linarith only [m]
  intro i
  change |x i| ≤ 60*δ ∧ |y i| ≤ 120*δ
  exact ⟨by linarith only [(g i).1, small], by linarith only [(g i).2, small]⟩

#print axioms contact_stability

/-- A single pair of radii suffices as a special case. -/
theorem cross_stability (a b : Fin 11 → ℝ) (R S δ : ℝ)
    (hb : InBox a b) (hd : 0 ≤ δ)
    (hm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      4 - δ ≤ |D (a i) (b i) (a j) (b j) (a k) (b k)|)
    (hx : ∀ i, |a i - X i| ≤ R) (hy : ∀ i, |b i - Y i| ≤ S)
    (budget : 18*R + 12*S + δ < 8) (thin : R ≤ 1/20 ∨ S ≤ 1/10) :
    ∀ i, |a i - X i| ≤ 60*δ ∧ |b i - Y i| ≤ 120*δ := by
  apply contact_stability a b δ hb hd hm
  intro i j k _ _ _ _
  refine ⟨0, 0, R, S, budget, thin, ?_⟩
  simp only [sub_zero]
  exact ⟨hx i, hx j, hx k, hy i, hy j, hy k⟩

#print axioms cross_stability

/-- In unit coordinates either narrow projection suffices, up to a
combined displacement strictly below 2/27. -/
theorem unit_square_cross (a b : Fin 11 → ℝ) (u v : ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (competitor : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (near : ∀ i, |a i - X i / 6| ≤ u ∧ |b i - Y i / 9| ≤ v)
    (budget : u + v < 2/27) (thin : u ≤ 1/120 ∨ v ≤ 1/90) :
    ∀ i, a i = X i / 6 ∧ b i = Y i / 9 := by
  have hb : InBox (fun i => 6*a i) (fun i => 9*b i) := by
    intro i
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := box i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm : Competitive (fun i => 6*a i) (fun i => 9*b i) := by
    intro i j k hij hik hjk
    rw [scaling]
    linarith only [competitor i j k hij hik hjk]
  have hx (i) : |6*a i - X i| ≤ 6*u := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).1
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hy (i) : |9*b i - Y i| ≤ 9*v := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).2
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have h := cross_stability _ _ (6*u) (9*v) 0 hb (le_refl _)
    (by intro i j k hij hik hjk; rw [sub_zero]; exact hm i j k hij hik hjk) hx hy (by linarith only [budget])
    (by rcases thin with t | t
        · left; linarith only [t]
        · right; linarith only [t])
  intro i
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h i).1
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h i).2
  exact ⟨by linarith only [h₁, h₂], by linarith only [h₃, h₄]⟩

#print axioms unit_square_cross
 
/-! Weighted contact exclusion. The 28 linear forms are allowed different
losses. A bound on three pair differences lets us recenter one projection
of the quadratic term independently at every contact. -/

private def RayBound (P : ℝ → Prop) : Prop :=
  ∃ e : ℝ, 0 ≤ e ∧ ∀ f, 0 ≤ f → (P f ↔ e ≤ f)

private theorem oneRay (w a : ℝ) (hw : 0 < w) :
    RayBound (fun t => -w*t ≤ a) := by
  refine ⟨max 0 (-a/w), le_max_left _ _, ?_⟩
  intro f hf
  rw [max_le_iff, and_iff_right hf, div_le_iff₀ hw]
  constructor <;> intro h <;> linarith only [h]

private theorem bothRay {P Q : ℝ → Prop}
    (hp : RayBound P) (hq : RayBound Q) :
    RayBound (fun t => P t ∧ Q t) := by
  obtain ⟨a, ha, la⟩ := hp
  obtain ⟨b, _, lb⟩ := hq
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro f hf
  change P f ∧ Q f ↔ max a b ≤ f
  rw [la f hf, lb f hf, max_le_iff]

private theorem centerThree {a b c d : ℝ}
    (ab : |a-b| ≤ d) (bc : |b-c| ≤ d) (ca : |c-a| ≤ d) :
    ∃ z, |a-z| ≤ d/2 ∧ |b-z| ≤ d/2 ∧ |c-z| ≤ d/2 := by
  refine ⟨max a (max b c) - d/2, ?_⟩
  obtain ⟨h1,h2⟩ := abs_le.mp ab
  obtain ⟨h3,h4⟩ := abs_le.mp bc
  obtain ⟨h5,h6⟩ := abs_le.mp ca
  simp only [abs_le, max_def]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private theorem smallX {x y z u v w c t : ℝ}
    (hu : |u-c| ≤ 1/5) (hv : |v-c| ≤ 1/5) (hw : |w-c| ≤ 1/5)
    (h1 : |x-y| ≤ 62/25*t) (h2 : |y-z| ≤ 62/25*t) (h3 : |z-x| ≤ 62/25*t) :
    D x u y v z w ≤ 124/125*t := by
  obtain ⟨m,hx,hy,hz⟩ := centerThree h1 h2 h3
  have h := (abs_le.mp (rectangle hx hy hz hu hv hw)).2
  unfold D at h ⊢
  linarith only [h]

private theorem smallY {x y z u v w c t : ℝ}
    (hx : |x-c| ≤ 2/15) (hy : |y-c| ≤ 2/15) (hz : |z-c| ≤ 2/15)
    (h1 : |u-v| ≤ 93/25*t) (h2 : |v-w| ≤ 93/25*t) (h3 : |w-u| ≤ 93/25*t) :
    D x u y v z w ≤ 124/125*t := by
  obtain ⟨m,hu,hv,hw⟩ := centerThree h1 h2 h3
  have h := (abs_le.mp (rectangle hx hy hz hu hv hw)).2
  unfold D at h ⊢
  linarith only [h]

private theorem orientWeighted {a b c d e f x u y v z w p q : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 6) (hc : 0 ≤ c ∧ c ≤ 6) (he : 0 ≤ e ∧ e ≤ 6)
    (hb : 0 ≤ b+u ∧ b+u ≤ 9) (hd : 0 ≤ d+v ∧ d+v ≤ 9) (hf : 0 ≤ f+w ∧ f+w ≤ 9)
    (hx : |x-p| ≤ 2/15) (hy : |y-p| ≤ 2/15) (hz : |z-p| ≤ 2/15)
    (hu : |u-q| ≤ 1/5) (hv : |v-q| ≤ 1/5) (hw : |w-q| ≤ 1/5)
    (hD : D a b c d e f = 4)
    (hm : 4 ≤ |D (a+x) (b+u) (c+y) (d+v) (e+z) (f+w)|) :
    0 ≤ (d-f)*x + (f-b)*y + (b-d)*z + (e-c)*u + (a-e)*v + (c-a)*w +
      D x u y v z w := by
  have h := (abs_le.mp (rectangle hx hy hz
    (centerBound hb) (centerBound hd) (centerBound hf))).1
  have g := (abs_le.mp (rectangle (centerBound ha) (centerBound hc)
    (centerBound he) hu hv hw)).1
  rcases le_abs.mp hm with r | r
  · unfold D at hD r ⊢
    linarith only [hD, r]
  · unfold D at hD r h g
    linarith only [hD, r, h, g]

private theorem gap0_1 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 0 - x 1| ≤ 62/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (5/18) * h2 + (1/12) * h4 + (1/12) * h5 + (5/18) * h6 + (1/12) * h9 +
      (1/3) * h10 + (1/12) * h17 + (1/3) * h18 + (1/18) * h24 + (1/18) * h25 +
      (1/6) * h26 + (1/6) * h27 + (4/9) * h28 + (4/9) * h29 + (5/6) * h30 +
      (5/6) * h31 + (5/6) * h32 + (5/6) * h33 + (4/9) * h34 + (4/9) * h35 +
      (974/75) * he
  · linear_combination
      (23/102) * h0 + (23/102) * h1 + (1/51) * h3 + (1/51) * h7 + (73/204) * h8 +
      (5/68) * h9 + (19/102) * h11 + (73/204) * h15 + (5/68) * h17 + (19/102) * h19 +
      (25/204) * h24 + (25/204) * h25 + (5/68) * h26 + (5/68) * h27 + (8/17) * h28 +
      (8/17) * h29 + (40/51) * h30 + (40/51) * h31 + (5/17) * h32 + (5/17) * h33 +
      (8/17) * h34 + (8/17) * h35 + (1658/1275) * he

private theorem gap0_2 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h14 : -100*E ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 0 - x 2| ≤ 62/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (17/48) * h2 + (5/144) * h3 + (1/18) * h4 + (1/36) * h5 + (1/16) * h6 +
      (7/144) * h7 + (1/6) * h8 + (1/12) * h9 + (5/12) * h10 + (1/12) * h11 +
      (1/36) * h26 + (5/36) * h27 + (1/2) * h28 + (1/6) * h29 + (1/2) * h30 +
      (1/6) * h32 + (2/3) * h33 + (5/12) * h34 + (1/4) * h35 + (14221/300) * he
  · linear_combination
      (2381/13644) * h0 + (691/13644) * h1 + (125/1137) * h3 + (512/3411) * h6 + (2045/13644) * h8 +
      (59/2274) * h13 + (53/4548) * h14 + (9545/27288) * h15 + (261/3032) * h17 + (1429/4548) * h19 +
      (15/3032) * h24 + (665/6822) * h25 + (665/9096) * h26 + (1607/2274) * h28 + (25/6822) * h29 +
      (1022/1137) * h30 + (3181/2274) * h31 + (1/2) * h32 + (1811/3411) * h34 + (68/379) * h35 +
      (1023596/28425) * he

private theorem gap0_3 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 0 - x 3| ≤ 62/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (17/48) * h2 + (5/144) * h3 + (1/18) * h4 + (1/36) * h5 + (1/16) * h6 +
      (7/144) * h7 + (1/6) * h8 + (1/12) * h9 + (5/12) * h10 + (1/12) * h11 +
      (1/36) * h26 + (5/36) * h27 + (1/2) * h28 + (1/6) * h29 + (3/2) * h30 +
      (1) * h31 + (1/6) * h32 + (2/3) * h33 + (5/12) * h34 + (1/4) * h35 +
      (14221/300) * he
  · linear_combination
      (499/3060) * h0 + (281/3060) * h1 + (5/51) * h3 + (26/153) * h6 + (127/765) * h8 +
      (3/680) * h11 + (1/136) * h13 + (4043/12240) * h15 + (31/272) * h17 + (53/408) * h18 +
      (91/340) * h19 + (27/680) * h24 + (44/765) * h25 + (15/136) * h26 + (17/30) * h28 +
      (19/90) * h29 + (1/2) * h31 + (1/2) * h32 + (43/90) * h34 + (3/10) * h35 +
      (577153/20400) * he

private theorem gap0_5 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 0 - x 5| ≤ 62/25*(91*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1967/9612) * h2 + (1237/6408) * h4 + (55/6408) * h5 + (11/3204) * h7 + (511/2136) * h8 +
      (23/89) * h10 + (235/3204) * h11 + (91/6408) * h17 + (91/1602) * h18 + (20/801) * h23 +
      (499/9612) * h24 + (359/6408) * h25 + (73/3204) * h26 + (359/2136) * h27 + (2839/4806) * h28 +
      (11/534) * h29 + (3659/3204) * h30 + (455/3204) * h31 + (347/3204) * h32 + (3551/3204) * h33 +
      (359/801) * h34 + (392/2403) * h35 + (586151/4450) * he
  · linear_combination
      (2237/10575) * h0 + (319/2350) * h1 + (646/10575) * h3 + (1469/6345) * h6 + (121/470) * h8 +
      (677/21150) * h11 + (89/21150) * h13 + (2417/7050) * h17 + (3877/10575) * h19 + (233/1175) * h22 +
      (2911/42300) * h24 + (5348/31725) * h25 + (241/1692) * h26 + (747/1175) * h28 + (11149/31725) * h29 +
      (1559/10575) * h30 + (12134/10575) * h31 + (1) * h32 + (17914/31725) * h34 + (4468/10575) * h35 +
      (578767/8460) * he

private theorem gap0_7 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 0 - x 7| ≤ 62/25*(91*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (17/48) * h2 + (5/144) * h3 + (1/18) * h4 + (1/36) * h5 + (1/16) * h6 +
      (7/144) * h7 + (1/6) * h8 + (1/12) * h9 + (5/12) * h10 + (1/12) * h11 +
      (1/36) * h26 + (5/36) * h27 + (1/2) * h28 + (1/6) * h29 + (3/2) * h30 +
      (1/6) * h32 + (5/3) * h33 + (5/12) * h34 + (1/4) * h35 + (38029/300) * he
  · linear_combination
      (13/60) * h0 + (19/60) * h1 + (1/45) * h2 + (16/45) * h6 + (1/24) * h8 +
      (1/8) * h9 + (1/20) * h11 + (3/40) * h15 + (3/8) * h17 + (1/2) * h18 +
      (1/5) * h19 + (1/12) * h20 + (97/360) * h24 + (29/180) * h25 + (3/8) * h26 +
      (1/12) * h27 + (23/90) * h28 + (107/90) * h29 + (3/2) * h31 + (3/2) * h32 +
      (22/45) * h34 + (43/45) * h35 + (893/600) * he

private theorem gap1_2 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 1 - x 2| ≤ 62/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (55/612) * h0 + (101/612) * h1 + (26/153) * h2 + (5/51) * h7 + (811/2448) * h8 +
      (31/272) * h9 + (25/204) * h10 + (37/136) * h11 + (101/612) * h15 + (1/136) * h18 +
      (1/136) * h20 + (37/612) * h24 + (5/136) * h25 + (15/136) * h27 + (61/306) * h28 +
      (59/102) * h29 + (1/2) * h30 + (1/2) * h33 + (5/17) * h34 + (74/153) * h35 +
      (577153/20400) * he
  · linear_combination
      (1/16) * h2 + (7/144) * h3 + (1/36) * h4 + (1/18) * h5 + (17/48) * h6 +
      (5/144) * h7 + (1/6) * h15 + (1/12) * h17 + (5/12) * h18 + (1/12) * h19 +
      (5/36) * h26 + (1/36) * h27 + (1/6) * h28 + (1/2) * h29 + (1) * h30 +
      (3/2) * h31 + (2/3) * h32 + (1/6) * h33 + (1/4) * h34 + (5/12) * h35 +
      (14221/300) * he

private theorem gap1_3 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h21 : -100*E ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 1 - x 3| ≤ 62/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (691/13644) * h0 + (2381/13644) * h1 + (512/3411) * h2 + (125/1137) * h7 + (9545/27288) * h8 +
      (261/3032) * h9 + (1429/4548) * h11 + (2045/13644) * h15 + (59/2274) * h20 + (53/4548) * h21 +
      (665/6822) * h24 + (15/3032) * h25 + (665/9096) * h27 + (25/6822) * h28 + (1607/2274) * h29 +
      (3181/2274) * h30 + (1022/1137) * h31 + (1/2) * h33 + (68/379) * h34 + (1811/3411) * h35 +
      (1023596/28425) * he
  · linear_combination
      (1/16) * h2 + (7/144) * h3 + (1/36) * h4 + (1/18) * h5 + (17/48) * h6 +
      (5/144) * h7 + (1/6) * h15 + (1/12) * h17 + (5/12) * h18 + (1/12) * h19 +
      (5/36) * h26 + (1/36) * h27 + (1/6) * h28 + (1/2) * h29 + (1/2) * h31 +
      (2/3) * h32 + (1/6) * h33 + (1/4) * h34 + (5/12) * h35 + (14221/300) * he

private theorem gap1_4 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 1 - x 4| ≤ 62/25*(91*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (319/2350) * h0 + (2237/10575) * h1 + (1469/6345) * h2 + (646/10575) * h7 + (2417/7050) * h9 +
      (3877/10575) * h11 + (121/470) * h15 + (677/21150) * h19 + (89/21150) * h20 + (233/1175) * h23 +
      (5348/31725) * h24 + (2911/42300) * h25 + (241/1692) * h27 + (11149/31725) * h28 + (747/1175) * h29 +
      (12134/10575) * h30 + (1559/10575) * h31 + (1) * h33 + (4468/10575) * h34 + (17914/31725) * h35 +
      (578767/8460) * he
  · linear_combination
      (11/3204) * h3 + (55/6408) * h4 + (1237/6408) * h5 + (1967/9612) * h6 + (91/6408) * h9 +
      (91/1602) * h10 + (511/2136) * h15 + (23/89) * h18 + (235/3204) * h19 + (20/801) * h22 +
      (359/6408) * h24 + (499/9612) * h25 + (359/2136) * h26 + (73/3204) * h27 + (11/534) * h28 +
      (2839/4806) * h29 + (455/3204) * h30 + (3659/3204) * h31 + (3551/3204) * h32 + (347/3204) * h33 +
      (392/2403) * h34 + (359/801) * h35 + (586151/4450) * he

private theorem gap1_6 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 1 - x 6| ≤ 62/25*(91*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (109/420) * h0 + (23/84) * h1 + (16/45) * h2 + (1/45) * h6 + (7/60) * h8 +
      (47/140) * h9 + (51/140) * h10 + (1/4) * h11 + (2/35) * h13 + (23/140) * h17 +
      (19/140) * h18 + (11/420) * h20 + (311/1260) * h24 + (463/2520) * h25 + (19/140) * h26 +
      (271/840) * h27 + (533/630) * h28 + (377/630) * h29 + (3/2) * h30 + (3/2) * h33 +
      (247/315) * h34 + (208/315) * h35 + (893/600) * he
  · linear_combination
      (1/16) * h2 + (7/144) * h3 + (1/36) * h4 + (1/18) * h5 + (17/48) * h6 +
      (5/144) * h7 + (1/6) * h15 + (1/12) * h17 + (5/12) * h18 + (1/12) * h19 +
      (5/36) * h26 + (1/36) * h27 + (1/6) * h28 + (1/2) * h29 + (3/2) * h31 +
      (5/3) * h32 + (1/6) * h33 + (1/4) * h34 + (5/12) * h35 + (38029/300) * he

private theorem gap2_4 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h16 : -81*E ≤ (6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 2 - x 4| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (64/529) * h0 + (316/23805) * h1 + (6392/71415) * h2 + (401/2645) * h6 + (887/23805) * h7 +
      (947/7935) * h9 + (1868/23805) * h11 + (2271/10580) * h15 + (287/2070) * h19 + (314/23805) * h20 +
      (13/460) * h23 + (1444/71415) * h24 + (11483/95220) * h25 + (1609/19044) * h27 + (39056/71415) * h28 +
      (27463/23805) * h30 + (31121/47610) * h31 + (1/2) * h33 + (9764/23805) * h34 + (9764/71415) * h35 +
      (25272263/476100) * he
  · linear_combination
      (4/135) * h1 + (239/2640) * h2 + (1049/23760) * h3 + (5/1188) * h4 + (145/1188) * h5 +
      (1321/23760) * h6 + (557/7920) * h7 + (721/2970) * h8 + (85/594) * h10 + (113/990) * h11 +
      (383/1980) * h15 + (41/1188) * h16 + (128/1485) * h19 + (7/132) * h26 + (5/1188) * h27 +
      (83/990) * h28 + (1451/2970) * h29 + (1/2) * h31 + (52/99) * h32 + (5/198) * h33 +
      (1099/5940) * h34 + (767/1980) * h35 + (1487201/29700) * he

private theorem gap2_5 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 2 - x 5| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (875/23718) * h0 + (233/23718) * h3 + (2915/47436) * h4 + (875/15812) * h6 + (875/47436) * h7 +
      (1127/47436) * h9 + (28/3953) * h11 + (3793/94872) * h15 + (2353/94872) * h17 + (1595/7906) * h18 +
      (357/15812) * h20 + (585/31624) * h24 + (365/31624) * h25 + (2353/94872) * h26 + (7013/94872) * h27 +
      (1108/3953) * h28 + (23431/23718) * h30 + (5786/11859) * h31 + (2353/23718) * h32 + (7106/11859) * h33 +
      (831/3953) * h34 + (277/3953) * h35 + (228038459/2371800) * he
  · linear_combination
      (1/27) * h0 + (7/54) * h1 + (1/9) * h2 + (1/4) * h6 + (1/12) * h7 +
      (59/216) * h8 + (23/144) * h10 + (5/48) * h11 + (11/108) * h15 + (1/8) * h17 +
      (1/144) * h18 + (7/48) * h19 + (7/72) * h25 + (1/8) * h26 + (7/9) * h29 +
      (1/2) * h31 + (1/2) * h32 + (7/36) * h34 + (7/12) * h35 + (3157/150) * he

private theorem gap2_6 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h12 : -81*E ≤ (4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h16 : -81*E ≤ (6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 2 - x 6| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (23/174) * h0 + (13/174) * h1 + (3/29) * h2 + (3/58) * h4 + (4/29) * h6 +
      (9/58) * h9 + (9/58) * h11 + (19/174) * h13 + (5/58) * h17 + (2/29) * h19 +
      (1/87) * h20 + (15/116) * h24 + (15/58) * h25 + (11/348) * h26 + (35/174) * h27 +
      (17/29) * h28 + (5/29) * h29 + (33/29) * h30 + (4/29) * h31 + (1) * h33 +
      (14/29) * h34 + (8/29) * h35 + (198551/2900) * he
  · linear_combination
      (2/105) * h0 + (2/105) * h1 + (16/105) * h2 + (2/21) * h3 + (1/21) * h4 +
      (1/21) * h5 + (16/105) * h6 + (2/21) * h7 + (23/70) * h8 + (4/21) * h11 +
      (1/42) * h12 + (23/70) * h15 + (1/42) * h16 + (4/21) * h19 + (8/21) * h28 +
      (8/21) * h29 + (1) * h31 + (8/7) * h32 + (1/7) * h33 + (8/21) * h34 +
      (8/21) * h35 + (39041/525) * he

private theorem gap2_7 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 2 - x 7| ≤ 62/25*(81*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1) * h30 + (1) * h33 + (5022/25) * he
  · linear_combination
      (340/1859) * h0 + (386/1859) * h1 + (1427/5577) * h2 + (25/3718) * h4 + (63/3718) * h5 +
      (463/1859) * h6 + (859/3718) * h9 + (57/143) * h10 + (9/169) * h11 + (835/3718) * h17 +
      (909/1859) * h18 + (1/169) * h20 + (691/5577) * h24 + (291/3718) * h25 + (449/1859) * h26 +
      (873/3718) * h27 + (3266/5577) * h28 + (1390/1859) * h29 + (1) * h31 + (1) * h32 +
      (1164/1859) * h34 + (3944/5577) * h35 + (13161/8450) * he

private theorem gap2_9 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 2 - x 9| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (3/16) * h0 + (49/528) * h1 + (1/8) * h2 + (49/528) * h4 + (37/198) * h6 +
      (13/44) * h9 + (71/264) * h11 + (25/264) * h15 + (1/528) * h19 + (1/528) * h20 +
      (2/11) * h24 + (1469/3168) * h25 + (409/1056) * h27 + (7/8) * h28 + (145/792) * h29 +
      (463/264) * h30 + (1/264) * h31 + (7/4) * h33 + (139/198) * h34 + (47/132) * h35 +
      (18377/800) * he
  · linear_combination
      (2933/16200) * h0 + (1693/16200) * h1 + (257/1350) * h2 + (31/216) * h5 + (1931/10800) * h6 +
      (109/2160) * h7 + (5633/16200) * h8 + (299/720) * h10 + (59/720) * h13 + (29467/64800) * h15 +
      (143/1440) * h17 + (193/2160) * h18 + (121/360) * h19 + (109/540) * h26 + (127/180) * h28 +
      (103/180) * h29 + (7/4) * h31 + (7/4) * h32 + (121/180) * h34 + (109/180) * h35 +
      (11333/21600) * he

private theorem gap3_4 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 3 - x 4| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (23/180) * h0 + (7/180) * h1 + (1/8) * h2 + (1/120) * h3 + (17/72) * h6 +
      (3/40) * h7 + (37/360) * h8 + (1/8) * h9 + (3/20) * h11 + (49/180) * h15 +
      (1/6) * h18 + (1/10) * h19 + (7/72) * h25 + (1/8) * h27 + (17/30) * h28 +
      (19/90) * h29 + (1/2) * h30 + (1/2) * h33 + (43/90) * h34 + (3/10) * h35 +
      (3157/150) * he
  · linear_combination
      (875/23718) * h1 + (875/15812) * h2 + (875/47436) * h3 + (2915/47436) * h5 + (233/23718) * h7 +
      (3793/94872) * h8 + (2353/94872) * h9 + (1595/7906) * h10 + (357/15812) * h13 + (1127/47436) * h17 +
      (28/3953) * h19 + (365/31624) * h24 + (585/31624) * h25 + (7013/94872) * h26 + (2353/94872) * h27 +
      (1108/3953) * h29 + (5786/11859) * h30 + (23431/23718) * h31 + (7106/11859) * h32 + (2353/23718) * h33 +
      (277/3953) * h34 + (831/3953) * h35 + (228038459/2371800) * he

private theorem gap3_5 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h12 : -81*E ≤ (4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 3 - x 5| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (4/135) * h0 + (1321/23760) * h2 + (557/7920) * h3 + (145/1188) * h4 + (5/1188) * h5 +
      (239/2640) * h6 + (1049/23760) * h7 + (383/1980) * h8 + (128/1485) * h11 + (41/1188) * h12 +
      (721/2970) * h15 + (85/594) * h18 + (113/990) * h19 + (5/1188) * h26 + (7/132) * h27 +
      (1451/2970) * h28 + (83/990) * h29 + (1/2) * h30 + (5/198) * h32 + (52/99) * h33 +
      (767/1980) * h34 + (1099/5940) * h35 + (1487201/29700) * he
  · linear_combination
      (316/23805) * h0 + (64/529) * h1 + (401/2645) * h2 + (887/23805) * h3 + (6392/71415) * h6 +
      (2271/10580) * h8 + (287/2070) * h11 + (314/23805) * h13 + (947/7935) * h17 + (1868/23805) * h19 +
      (13/460) * h22 + (11483/95220) * h24 + (1444/71415) * h25 + (1609/19044) * h26 + (39056/71415) * h29 +
      (31121/47610) * h30 + (27463/23805) * h31 + (1/2) * h32 + (9764/71415) * h34 + (9764/23805) * h35 +
      (25272263/476100) * he

private theorem gap3_6 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 3 - x 6| ≤ 62/25*(81*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (340/1859) * h0 + (386/1859) * h1 + (1427/5577) * h2 + (25/3718) * h4 + (63/3718) * h5 +
      (463/1859) * h6 + (859/3718) * h9 + (57/143) * h10 + (9/169) * h11 + (835/3718) * h17 +
      (909/1859) * h18 + (1/169) * h20 + (691/5577) * h24 + (291/3718) * h25 + (449/1859) * h26 +
      (873/3718) * h27 + (3266/5577) * h28 + (1390/1859) * h29 + (1) * h30 + (1) * h33 +
      (1164/1859) * h34 + (3944/5577) * h35 + (13161/8450) * he
  · linear_combination
      (1) * h31 + (1) * h32 + (5022/25) * he

private theorem gap3_7 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h12 : -81*E ≤ (4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h16 : -81*E ≤ (6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 3 - x 7| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (2/105) * h0 + (2/105) * h1 + (16/105) * h2 + (2/21) * h3 + (1/21) * h4 +
      (1/21) * h5 + (16/105) * h6 + (2/21) * h7 + (23/70) * h8 + (4/21) * h11 +
      (1/42) * h12 + (23/70) * h15 + (1/42) * h16 + (4/21) * h19 + (8/21) * h28 +
      (8/21) * h29 + (1) * h30 + (1/7) * h32 + (8/7) * h33 + (8/21) * h34 +
      (8/21) * h35 + (39041/525) * he
  · linear_combination
      (23/174) * h0 + (13/174) * h1 + (3/29) * h2 + (3/58) * h4 + (4/29) * h6 +
      (9/58) * h9 + (9/58) * h11 + (19/174) * h13 + (5/58) * h17 + (2/29) * h19 +
      (1/87) * h20 + (15/116) * h24 + (15/58) * h25 + (11/348) * h26 + (35/174) * h27 +
      (17/29) * h28 + (5/29) * h29 + (4/29) * h30 + (33/29) * h31 + (1) * h32 +
      (14/29) * h34 + (8/29) * h35 + (198551/2900) * he

private theorem gap3_10 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 3 - x 10| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1693/16200) * h0 + (2933/16200) * h1 + (1931/10800) * h2 + (109/2160) * h3 + (31/216) * h4 +
      (257/1350) * h6 + (29467/64800) * h8 + (143/1440) * h9 + (193/2160) * h10 + (121/360) * h11 +
      (5633/16200) * h15 + (299/720) * h18 + (59/720) * h20 + (109/540) * h27 + (103/180) * h28 +
      (127/180) * h29 + (7/4) * h30 + (7/4) * h33 + (109/180) * h34 + (121/180) * h35 +
      (11333/21600) * he
  · linear_combination
      (49/528) * h0 + (3/16) * h1 + (37/198) * h2 + (49/528) * h5 + (1/8) * h6 +
      (25/264) * h8 + (1/528) * h11 + (1/528) * h13 + (13/44) * h17 + (71/264) * h19 +
      (1469/3168) * h24 + (2/11) * h25 + (409/1056) * h26 + (145/792) * h28 + (7/8) * h29 +
      (1/264) * h30 + (463/264) * h31 + (7/4) * h32 + (47/132) * h34 + (139/198) * h35 +
      (18377/800) * he

private theorem gap4_5 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h14 : -100*E ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h21 : -100*E ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 4 - x 5| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (3/139) * h3 + (15/278) * h4 + (15/278) * h5 + (3/139) * h7 + (2/139) * h9 +
      (15/139) * h10 + (10/417) * h13 + (11/834) * h14 + (2/139) * h17 + (15/139) * h18 +
      (10/417) * h20 + (11/834) * h21 + (47/834) * h26 + (47/834) * h27 + (18/139) * h28 +
      (18/139) * h29 + (82/417) * h30 + (82/417) * h31 + (73/139) * h32 + (73/139) * h33 +
      (18/139) * h34 + (18/139) * h35 + (1007074/10425) * he
  · linear_combination
      (2/15) * h0 + (2/15) * h1 + (8/45) * h2 + (8/45) * h6 + (13/60) * h8 +
      (1/12) * h9 + (1/6) * h11 + (13/60) * h15 + (1/12) * h17 + (1/6) * h19 +
      (5/36) * h24 + (5/36) * h25 + (1/12) * h26 + (1/12) * h27 + (4/9) * h28 +
      (4/9) * h29 + (2/3) * h30 + (2/3) * h31 + (1/3) * h32 + (1/3) * h33 +
      (4/9) * h34 + (4/9) * h35 + (17/25) * he

private theorem gap4_6 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 4 - x 6| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (685/14196) * h0 + (1205/14196) * h1 + (15/169) * h2 + (85/1014) * h5 + (50/1521) * h6 +
      (19/182) * h9 + (2543/14196) * h10 + (43/676) * h11 + (347/7098) * h13 + (241/4732) * h17 +
      (677/14196) * h18 + (5/364) * h20 + (346/3549) * h24 + (8321/85176) * h25 + (261/2366) * h26 +
      (71/728) * h27 + (265/2366) * h28 + (9445/21294) * h29 + (1/2) * h30 + (1/2) * h33 +
      (2075/10647) * h34 + (1280/3549) * h35 + (5142707/101400) * he
  · linear_combination
      (64/529) * h0 + (316/23805) * h1 + (6392/71415) * h2 + (401/2645) * h6 + (887/23805) * h7 +
      (947/7935) * h9 + (1868/23805) * h11 + (2271/10580) * h15 + (287/2070) * h19 + (314/23805) * h20 +
      (13/460) * h23 + (1444/71415) * h24 + (11483/95220) * h25 + (1609/19044) * h27 + (39056/71415) * h28 +
      (3658/23805) * h30 + (31121/47610) * h31 + (1) * h32 + (1/2) * h33 + (9764/23805) * h34 +
      (9764/71415) * h35 + (25272263/476100) * he

private theorem gap4_7 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h14 : -100*E ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 4 - x 7| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (23/627) * h1 + (23/418) * h2 + (23/1254) * h3 + (179/2926) * h5 + (43/4389) * h7 +
      (188/4389) * h8 + (373/17556) * h9 + (257/1254) * h10 + (167/8778) * h13 + (67/8778) * h14 +
      (115/4389) * h17 + (46/4389) * h19 + (3/5852) * h22 + (263/17556) * h25 + (97/1254) * h26 +
      (373/17556) * h27 + (408/1463) * h29 + (1/2) * h30 + (5135/8778) * h32 + (4762/4389) * h33 +
      (102/1463) * h34 + (306/1463) * h35 + (10546708/109725) * he
  · linear_combination
      (319/1816) * h0 + (889/16344) * h1 + (10463/73548) * h2 + (817/49032) * h4 + (940/6129) * h6 +
      (1055/8172) * h9 + (1349/24516) * h11 + (343/2043) * h17 + (10243/49032) * h19 + (1045/16344) * h20 +
      (701/8172) * h22 + (10981/73548) * h24 + (17377/98064) * h25 + (671/8172) * h26 + (11159/98064) * h27 +
      (56591/73548) * h28 + (481/24516) * h29 + (415/24516) * h30 + (12673/24516) * h31 + (1/2) * h32 +
      (1189/2043) * h34 + (7615/36774) * h35 + (25469083/2451600) * he

private theorem gap5_6 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h21 : -100*E ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 5 - x 6| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (889/16344) * h0 + (319/1816) * h1 + (940/6129) * h2 + (817/49032) * h5 + (10463/73548) * h6 +
      (343/2043) * h9 + (10243/49032) * h11 + (1045/16344) * h13 + (1055/8172) * h17 + (1349/24516) * h19 +
      (701/8172) * h23 + (17377/98064) * h24 + (10981/73548) * h25 + (11159/98064) * h26 + (671/8172) * h27 +
      (481/24516) * h28 + (56591/73548) * h29 + (12673/24516) * h30 + (415/24516) * h31 + (1/2) * h33 +
      (7615/36774) * h34 + (1189/2043) * h35 + (25469083/2451600) * he
  · linear_combination
      (23/627) * h0 + (43/4389) * h3 + (179/2926) * h4 + (23/418) * h6 + (23/1254) * h7 +
      (115/4389) * h9 + (46/4389) * h11 + (188/4389) * h15 + (373/17556) * h17 + (257/1254) * h18 +
      (167/8778) * h20 + (67/8778) * h21 + (3/5852) * h23 + (263/17556) * h24 + (373/17556) * h26 +
      (97/1254) * h27 + (408/1463) * h28 + (1/2) * h31 + (4762/4389) * h32 + (5135/8778) * h33 +
      (306/1463) * h34 + (102/1463) * h35 + (10546708/109725) * he

private theorem gap5_7 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 5 - x 7| ≤ 62/25*(56*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (316/23805) * h0 + (64/529) * h1 + (401/2645) * h2 + (887/23805) * h3 + (6392/71415) * h6 +
      (2271/10580) * h8 + (287/2070) * h11 + (314/23805) * h13 + (947/7935) * h17 + (1868/23805) * h19 +
      (13/460) * h22 + (11483/95220) * h24 + (1444/71415) * h25 + (1609/19044) * h26 + (39056/71415) * h29 +
      (31121/47610) * h30 + (3658/23805) * h31 + (1/2) * h32 + (1) * h33 + (9764/71415) * h34 +
      (9764/23805) * h35 + (25272263/476100) * he
  · linear_combination
      (4261/54756) * h0 + (233/4212) * h1 + (50/1521) * h2 + (85/1014) * h4 + (15/169) * h6 +
      (1123/18252) * h9 + (677/18252) * h11 + (1139/54756) * h13 + (428/4563) * h17 + (115/507) * h18 +
      (121/4563) * h19 + (1145/27378) * h20 + (3953/36504) * h24 + (61/702) * h25 + (9133/109512) * h26 +
      (3407/27378) * h27 + (3661/9126) * h28 + (1409/9126) * h29 + (1/2) * h31 + (1/2) * h32 +
      (1549/4563) * h34 + (986/4563) * h35 + (5142707/101400) * he

private theorem gap6_8 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 6 - x 8| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (103/892) * h0 + (57/892) * h2 + (35/1784) * h4 + (309/1784) * h6 + (103/1784) * h7 +
      (35/223) * h9 + (59/446) * h11 + (87/1784) * h15 + (63/1784) * h18 + (87/1784) * h19 +
      (75/892) * h20 + (55/446) * h24 + (69/892) * h25 + (30/223) * h27 + (126/223) * h28 +
      (155/446) * h30 + (87/892) * h31 + (1) * h32 + (5/4) * h33 + (189/446) * h34 +
      (63/446) * h35 + (1780501/22300) * he
  · linear_combination
      (103/892) * h1 + (309/1784) * h2 + (103/1784) * h3 + (35/1784) * h5 + (57/892) * h6 +
      (87/1784) * h8 + (63/1784) * h10 + (87/1784) * h11 + (75/892) * h13 + (35/223) * h17 +
      (59/446) * h19 + (69/892) * h24 + (55/446) * h25 + (30/223) * h26 + (126/223) * h29 +
      (87/892) * h30 + (155/446) * h31 + (1/4) * h32 + (63/446) * h34 + (189/446) * h35 +
      (1780501/22300) * he

private theorem gap6_9 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 6 - x 9| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (3/16) * h0 + (49/528) * h1 + (1/8) * h2 + (49/528) * h4 + (37/198) * h6 +
      (13/44) * h9 + (71/264) * h11 + (25/264) * h15 + (1/528) * h19 + (1/528) * h20 +
      (2/11) * h24 + (1469/3168) * h25 + (409/1056) * h27 + (7/8) * h28 + (145/792) * h29 +
      (199/264) * h30 + (1/264) * h31 + (1) * h32 + (7/4) * h33 + (139/198) * h34 +
      (47/132) * h35 + (18377/800) * he
  · linear_combination
      (1553/16200) * h0 + (913/16200) * h1 + (137/1350) * h2 + (7/216) * h5 + (1271/10800) * h6 +
      (49/2160) * h7 + (1553/16200) * h8 + (119/720) * h10 + (119/720) * h13 + (3847/64800) * h15 +
      (203/1440) * h17 + (133/2160) * h18 + (61/360) * h19 + (49/540) * h26 + (67/180) * h28 +
      (43/180) * h29 + (3/4) * h31 + (3/4) * h32 + (61/180) * h34 + (49/180) * h35 +
      (2093993/21600) * he

private theorem gap6_10 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 6 - x 10| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (913/16200) * h0 + (1553/16200) * h1 + (1271/10800) * h2 + (49/2160) * h3 + (7/216) * h4 +
      (137/1350) * h6 + (3847/64800) * h8 + (203/1440) * h9 + (133/2160) * h10 + (61/360) * h11 +
      (1553/16200) * h15 + (119/720) * h18 + (119/720) * h20 + (49/540) * h27 + (43/180) * h28 +
      (67/180) * h29 + (3/4) * h30 + (1) * h32 + (7/4) * h33 + (49/180) * h34 +
      (61/180) * h35 + (1611881/21600) * he
  · linear_combination
      (49/528) * h0 + (3/16) * h1 + (37/198) * h2 + (49/528) * h5 + (1/8) * h6 +
      (25/264) * h8 + (1/528) * h11 + (1/528) * h13 + (13/44) * h17 + (71/264) * h19 +
      (1469/3168) * h24 + (2/11) * h25 + (409/1056) * h26 + (145/792) * h28 + (7/8) * h29 +
      (1/264) * h30 + (199/264) * h31 + (3/4) * h32 + (47/132) * h34 + (139/198) * h35 +
      (521/800) * he

private theorem gap7_8 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 7 - x 8| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (103/892) * h0 + (57/892) * h2 + (35/1784) * h4 + (309/1784) * h6 + (103/1784) * h7 +
      (35/223) * h9 + (59/446) * h11 + (87/1784) * h15 + (63/1784) * h18 + (87/1784) * h19 +
      (75/892) * h20 + (55/446) * h24 + (69/892) * h25 + (30/223) * h27 + (126/223) * h28 +
      (155/446) * h30 + (87/892) * h31 + (1/4) * h33 + (189/446) * h34 + (63/446) * h35 +
      (1780501/22300) * he
  · linear_combination
      (103/892) * h1 + (309/1784) * h2 + (103/1784) * h3 + (35/1784) * h5 + (57/892) * h6 +
      (87/1784) * h8 + (63/1784) * h10 + (87/1784) * h11 + (75/892) * h13 + (35/223) * h17 +
      (59/446) * h19 + (69/892) * h24 + (55/446) * h25 + (30/223) * h26 + (126/223) * h29 +
      (87/892) * h30 + (155/446) * h31 + (5/4) * h32 + (1) * h33 + (63/446) * h34 +
      (189/446) * h35 + (1780501/22300) * he

private theorem gap7_9 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 7 - x 9| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (3/16) * h0 + (49/528) * h1 + (1/8) * h2 + (49/528) * h4 + (37/198) * h6 +
      (13/44) * h9 + (71/264) * h11 + (25/264) * h15 + (1/528) * h19 + (1/528) * h20 +
      (2/11) * h24 + (1469/3168) * h25 + (409/1056) * h27 + (7/8) * h28 + (145/792) * h29 +
      (199/264) * h30 + (1/264) * h31 + (3/4) * h33 + (139/198) * h34 + (47/132) * h35 +
      (521/800) * he
  · linear_combination
      (1553/16200) * h0 + (913/16200) * h1 + (137/1350) * h2 + (7/216) * h5 + (1271/10800) * h6 +
      (49/2160) * h7 + (1553/16200) * h8 + (119/720) * h10 + (119/720) * h13 + (3847/64800) * h15 +
      (203/1440) * h17 + (133/2160) * h18 + (61/360) * h19 + (49/540) * h26 + (67/180) * h28 +
      (43/180) * h29 + (3/4) * h31 + (7/4) * h32 + (1) * h33 + (61/180) * h34 +
      (49/180) * h35 + (1611881/21600) * he

private theorem gap7_10 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 7 - x 10| ≤ 62/25*(78*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (913/16200) * h0 + (1553/16200) * h1 + (1271/10800) * h2 + (49/2160) * h3 + (7/216) * h4 +
      (137/1350) * h6 + (3847/64800) * h8 + (203/1440) * h9 + (133/2160) * h10 + (61/360) * h11 +
      (1553/16200) * h15 + (119/720) * h18 + (119/720) * h20 + (49/540) * h27 + (43/180) * h28 +
      (67/180) * h29 + (3/4) * h30 + (3/4) * h33 + (49/180) * h34 + (61/180) * h35 +
      (2093993/21600) * he
  · linear_combination
      (49/528) * h0 + (3/16) * h1 + (37/198) * h2 + (49/528) * h5 + (1/8) * h6 +
      (25/264) * h8 + (1/528) * h11 + (1/528) * h13 + (13/44) * h17 + (71/264) * h19 +
      (1469/3168) * h24 + (2/11) * h25 + (409/1056) * h26 + (145/792) * h28 + (7/8) * h29 +
      (1/264) * h30 + (199/264) * h31 + (7/4) * h32 + (1) * h33 + (47/132) * h34 +
      (139/198) * h35 + (18377/800) * he

private theorem gap8_9 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 8 - x 9| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (17/1260) * h0 + (101/1260) * h1 + (199/1120) * h2 + (697/10080) * h3 + (7603/30240) * h6 +
      (127/1120) * h7 + (41/252) * h9 + (131/630) * h11 + (11/120) * h15 + (19/504) * h17 +
      (73/1260) * h19 + (505/1512) * h25 + (19/504) * h26 + (41/252) * h27 + (59/420) * h28 +
      (2489/3780) * h29 + (5/7) * h30 + (3/14) * h31 + (19/126) * h32 + (41/63) * h33 +
      (2041/7560) * h34 + (1333/2520) * h35 + (282451/6300) * he
  · linear_combination
      (47/396) * h0 + (59/1188) * h2 + (35/792) * h4 + (47/264) * h6 + (47/792) * h7 +
      (185/1584) * h8 + (73/1584) * h9 + (89/792) * h11 + (31/198) * h13 + (25/396) * h15 +
      (31/396) * h17 + (131/792) * h19 + (5/88) * h20 + (5/264) * h23 + (85/1188) * h24 +
      (17/396) * h27 + (182/297) * h28 + (1/2) * h31 + (124/99) * h32 + (149/198) * h33 +
      (91/198) * h34 + (91/594) * h35 + (2757827/39600) * he

private theorem gap8_10 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |x 8 - x 10| ≤ 62/25*(69*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (47/396) * h1 + (47/264) * h2 + (47/792) * h3 + (35/792) * h5 + (59/1188) * h6 +
      (25/396) * h8 + (31/396) * h9 + (131/792) * h11 + (5/88) * h13 + (185/1584) * h15 +
      (73/1584) * h17 + (89/792) * h19 + (31/198) * h20 + (5/264) * h22 + (85/1188) * h25 +
      (17/396) * h26 + (182/297) * h29 + (1/2) * h30 + (149/198) * h32 + (124/99) * h33 +
      (91/594) * h34 + (91/198) * h35 + (2757827/39600) * he
  · linear_combination
      (101/1260) * h0 + (17/1260) * h1 + (59/945) * h2 + (11/30) * h6 + (23/126) * h7 +
      (11/120) * h8 + (19/504) * h9 + (73/1260) * h11 + (41/252) * h17 + (131/630) * h19 +
      (691/3780) * h24 + (127/840) * h25 + (41/252) * h26 + (19/504) * h27 + (673/1890) * h28 +
      (31/70) * h29 + (3/14) * h30 + (5/7) * h31 + (41/63) * h32 + (19/126) * h33 +
      (17/45) * h34 + (398/945) * h35 + (282451/6300) * he

private theorem gap11_15 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 0 - y 4| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/30) * h0 + (1/5) * h1 + (7/45) * h2 + (7/45) * h6 + (1/5) * h8 +
      (1/6) * h9 + (1/3) * h11 + (11/30) * h15 + (1/6) * h17 + (1/3) * h19 +
      (5/18) * h24 + (5/18) * h25 + (1/6) * h26 + (1/6) * h27 + (8/9) * h28 +
      (8/9) * h29 + (4/3) * h30 + (4/3) * h31 + (2/3) * h32 + (2/3) * h33 +
      (8/9) * h34 + (8/9) * h35 + (59/50) * he
  · linear_combination
      (1/6) * h0 + (1/6) * h4 + (1/6) * h5 + (1/6) * h8 + (1/6) * h22 +
      (1/6) * h23 + (2/3) * h32 + (2/3) * h33 + (22697/150) * he

private theorem gap11_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 0 - y 8| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/9) * h0 + (1/9) * h1 + (4/27) * h2 + (7/36) * h6 + (1/36) * h7 +
      (2/9) * h9 + (2/9) * h11 + (2/9) * h17 + (2/9) * h19 + (5/27) * h24 +
      (2/9) * h25 + (2/9) * h26 + (2/9) * h27 + (37/27) * h28 + (4/9) * h29 +
      (2/3) * h30 + (2/3) * h31 + (8/9) * h32 + (8/9) * h33 + (8/9) * h34 +
      (25/27) * h35 + (41107/900) * he
  · linear_combination
      (59/360) * h0 + (13/120) * h1 + (17/60) * h2 + (7/72) * h3 + (13/144) * h4 +
      (5/144) * h5 + (19/120) * h6 + (109/360) * h8 + (1/48) * h9 + (31/72) * h10 +
      (5/72) * h13 + (203/720) * h15 + (25/72) * h18 + (1/9) * h27 + (1/3) * h29 +
      (25/24) * h30 + (25/24) * h31 + (5/8) * h32 + (5/8) * h33 + (1/3) * h34 +
      (231893/3600) * he

private theorem gap11_20 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 0 - y 9| ≤ 93/25*(60*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1) * h28 + (1) * h34 + (1116/5) * he
  · linear_combination
      (127/675) * h0 + (17/675) * h1 + (403/900) * h2 + (11/60) * h3 + (2/45) * h5 +
      (143/900) * h6 + (1/36) * h7 + (142/675) * h8 + (2/15) * h9 + (26/45) * h10 +
      (242/675) * h15 + (1/15) * h17 + (1/30) * h18 + (3/10) * h19 + (1/9) * h26 +
      (2/15) * h27 + (1/3) * h28 + (22/15) * h30 + (22/15) * h31 + (8/15) * h32 +
      (8/15) * h33 + (1/3) * h35 + (11383/450) * he

private theorem gap12_16 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 1 - y 5| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/5) * h0 + (1/30) * h1 + (7/45) * h2 + (7/45) * h6 + (11/30) * h8 +
      (1/6) * h9 + (1/3) * h11 + (1/5) * h15 + (1/6) * h17 + (1/3) * h19 +
      (5/18) * h24 + (5/18) * h25 + (1/6) * h26 + (1/6) * h27 + (8/9) * h28 +
      (8/9) * h29 + (4/3) * h30 + (4/3) * h31 + (2/3) * h32 + (2/3) * h33 +
      (8/9) * h34 + (8/9) * h35 + (59/50) * he
  · linear_combination
      (1/6) * h1 + (1/6) * h4 + (1/6) * h5 + (1/6) * h15 + (1/6) * h22 +
      (1/6) * h23 + (2/3) * h32 + (2/3) * h33 + (22697/150) * he

private theorem gap12_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 1 - y 8| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/9) * h0 + (1/9) * h1 + (4/27) * h2 + (7/36) * h6 + (1/36) * h7 +
      (2/9) * h9 + (2/9) * h11 + (2/9) * h17 + (2/9) * h19 + (5/27) * h24 +
      (2/9) * h25 + (2/9) * h26 + (2/9) * h27 + (10/27) * h28 + (13/9) * h29 +
      (2/3) * h30 + (2/3) * h31 + (8/9) * h32 + (8/9) * h33 + (8/9) * h34 +
      (25/27) * h35 + (41107/900) * he
  · linear_combination
      (13/120) * h0 + (59/360) * h1 + (19/120) * h2 + (5/144) * h4 + (13/144) * h5 +
      (17/60) * h6 + (7/72) * h7 + (203/720) * h8 + (25/72) * h10 + (109/360) * h15 +
      (1/48) * h17 + (31/72) * h18 + (5/72) * h20 + (1/9) * h26 + (1/3) * h28 +
      (25/24) * h30 + (25/24) * h31 + (5/8) * h32 + (5/8) * h33 + (1/3) * h35 +
      (231893/3600) * he

private theorem gap12_21 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 1 - y 10| ≤ 93/25*(60*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1) * h29 + (1) * h35 + (1116/5) * he
  · linear_combination
      (17/675) * h0 + (127/675) * h1 + (143/900) * h2 + (1/36) * h3 + (2/45) * h4 +
      (403/900) * h6 + (11/60) * h7 + (242/675) * h8 + (1/15) * h9 + (1/30) * h10 +
      (3/10) * h11 + (142/675) * h15 + (2/15) * h17 + (26/45) * h18 + (2/15) * h26 +
      (1/9) * h27 + (1/3) * h29 + (22/15) * h30 + (22/15) * h31 + (8/15) * h32 +
      (8/15) * h33 + (1/3) * h34 + (11383/450) * he

private theorem gap13_15 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 2 - y 4| ≤ 93/25*(62*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (161/579) * h0 + (322/1737) * h2 + (161/386) * h6 + (161/1158) * h7 + (61/579) * h9 +
      (167/579) * h11 + (391/2316) * h15 + (221/2316) * h17 + (97/579) * h18 + (71/386) * h19 +
      (23/1158) * h23 + (269/6948) * h24 + (175/1158) * h25 + (221/2316) * h26 + (33/386) * h27 +
      (2254/1737) * h28 + (713/579) * h30 + (713/579) * h31 + (221/579) * h32 + (221/579) * h33 +
      (274/579) * h34 + (1432/1737) * h35 + (1751503/28950) * he
  · linear_combination
      (1/9) * h1 + (1/6) * h2 + (1/18) * h3 + (1/9) * h5 + (5/36) * h8 +
      (1/4) * h9 + (5/14) * h10 + (5/63) * h13 + (23/126) * h15 + (1/14) * h18 +
      (1/42) * h19 + (1/14) * h22 + (11/84) * h25 + (1/4) * h27 + (2/3) * h29 +
      (1/3) * h30 + (1/3) * h31 + (1) * h32 + (1) * h33 + (2/3) * h34 +
      (51061/525) * he

private theorem gap13_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 2 - y 8| ≤ 93/25*(62*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1258/3363) * h0 + (9857/60534) * h2 + (5239/40356) * h4 + (127/6726) * h5 + (2389/4484) * h6 +
      (2389/13452) * h7 + (149/1121) * h9 + (2635/10089) * h11 + (1499/6726) * h17 + (2998/10089) * h19 +
      (2057/13452) * h23 + (542/30267) * h24 + (2368/10089) * h25 + (271/1121) * h26 + (1108/10089) * h27 +
      (58075/30267) * h28 + (10493/10089) * h30 + (10493/10089) * h31 + (3379/3363) * h32 + (3379/3363) * h33 +
      (6952/10089) * h34 + (37219/30267) * h35 + (74297/8550) * he
  · linear_combination
      (1/6) * h1 + (1/4) * h2 + (1/12) * h3 + (1/6) * h5 + (1/2) * h8 +
      (1/6) * h9 + (2/3) * h10 + (2/3) * h15 + (1/3) * h19 + (1/6) * h22 +
      (1/6) * h25 + (1/6) * h27 + (1) * h29 + (5/3) * h30 + (5/3) * h31 +
      (2/3) * h32 + (2/3) * h33 + (1) * h34 + (67/300) * he

private theorem gap13_21 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 2 - y 10| ≤ 93/25*(100*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (88/267) * h0 + (83/534) * h2 + (103/1068) * h4 + (5/89) * h5 + (73/178) * h6 +
      (73/534) * h7 + (23/534) * h8 + (38/267) * h11 + (19/267) * h17 + (85/267) * h18 +
      (3/89) * h20 + (85/1068) * h23 + (34/267) * h26 + (5/3) * h28 + (190/267) * h30 +
      (190/267) * h31 + (166/267) * h32 + (166/267) * h33 + (5/3) * h35 + (255335/1068) * he
  · linear_combination
      (41/138) * h1 + (41/92) * h2 + (41/276) * h3 + (103/276) * h6 + (29/276) * h7 +
      (11/23) * h8 + (20/69) * h9 + (127/138) * h10 + (3/46) * h11 + (40/69) * h15 +
      (20/69) * h17 + (11/69) * h18 + (12/23) * h19 + (17/69) * h25 + (20/69) * h26 +
      (20/69) * h27 + (5/3) * h29 + (173/69) * h30 + (173/69) * h31 + (80/69) * h32 +
      (80/69) * h33 + (5/3) * h34 + (54/23) * he

private theorem gap14_16 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 3 - y 5| ≤ 93/25*(62*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (161/579) * h1 + (161/386) * h2 + (161/1158) * h3 + (322/1737) * h6 + (391/2316) * h8 +
      (221/2316) * h9 + (97/579) * h10 + (71/386) * h11 + (61/579) * h17 + (167/579) * h19 +
      (23/1158) * h22 + (175/1158) * h24 + (269/6948) * h25 + (33/386) * h26 + (221/2316) * h27 +
      (2254/1737) * h29 + (713/579) * h30 + (713/579) * h31 + (221/579) * h32 + (221/579) * h33 +
      (1432/1737) * h34 + (274/579) * h35 + (1751503/28950) * he
  · linear_combination
      (1/9) * h0 + (1/9) * h4 + (1/6) * h6 + (1/18) * h7 + (23/126) * h8 +
      (1/14) * h10 + (1/42) * h11 + (5/36) * h15 + (1/4) * h17 + (5/14) * h18 +
      (5/63) * h20 + (1/14) * h23 + (11/84) * h24 + (1/4) * h26 + (2/3) * h28 +
      (1/3) * h30 + (1/3) * h31 + (1) * h32 + (1) * h33 + (2/3) * h35 +
      (51061/525) * he

private theorem gap14_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 3 - y 8| ≤ 93/25*(62*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1258/3363) * h1 + (2389/4484) * h2 + (2389/13452) * h3 + (127/6726) * h4 + (5239/40356) * h5 +
      (9857/60534) * h6 + (1499/6726) * h9 + (2998/10089) * h11 + (149/1121) * h17 + (2635/10089) * h19 +
      (2057/13452) * h22 + (2368/10089) * h24 + (542/30267) * h25 + (1108/10089) * h26 + (271/1121) * h27 +
      (58075/30267) * h29 + (10493/10089) * h30 + (10493/10089) * h31 + (3379/3363) * h32 + (3379/3363) * h33 +
      (37219/30267) * h34 + (6952/10089) * h35 + (74297/8550) * he
  · linear_combination
      (1/6) * h0 + (1/6) * h4 + (1/4) * h6 + (1/12) * h7 + (2/3) * h8 +
      (1/3) * h11 + (1/2) * h15 + (1/6) * h17 + (2/3) * h18 + (1/6) * h23 +
      (1/6) * h24 + (1/6) * h26 + (1) * h28 + (5/3) * h30 + (5/3) * h31 +
      (2/3) * h32 + (2/3) * h33 + (1) * h35 + (67/300) * he

private theorem gap14_20 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 3 - y 9| ≤ 93/25*(100*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (88/267) * h1 + (73/178) * h2 + (73/534) * h3 + (5/89) * h4 + (103/1068) * h5 +
      (83/534) * h6 + (19/267) * h9 + (85/267) * h10 + (3/89) * h13 + (23/534) * h15 +
      (38/267) * h19 + (85/1068) * h22 + (34/267) * h27 + (5/3) * h29 + (190/267) * h30 +
      (190/267) * h31 + (166/267) * h32 + (166/267) * h33 + (5/3) * h34 + (255335/1068) * he
  · linear_combination
      (41/138) * h0 + (103/276) * h2 + (29/276) * h3 + (41/92) * h6 + (41/276) * h7 +
      (40/69) * h8 + (20/69) * h9 + (11/69) * h10 + (12/23) * h11 + (11/23) * h15 +
      (20/69) * h17 + (127/138) * h18 + (3/46) * h19 + (17/69) * h24 + (20/69) * h26 +
      (20/69) * h27 + (5/3) * h28 + (173/69) * h30 + (173/69) * h31 + (80/69) * h32 +
      (80/69) * h33 + (5/3) * h35 + (54/23) * he

private theorem gap15_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 4 - y 8| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (385/2242) * h0 + (868/10089) * h2 + (287/6726) * h4 + (124/1121) * h5 + (411/4484) * h6 +
      (137/4484) * h7 + (307/2242) * h9 + (229/3363) * h11 + (16/1121) * h17 + (64/3363) * h19 +
      (93/2242) * h23 + (467/10089) * h24 + (395/6726) * h25 + (140/1121) * h26 + (929/6726) * h27 +
      (8659/10089) * h28 + (224/3363) * h30 + (224/3363) * h31 + (808/1121) * h32 + (808/1121) * h33 +
      (1324/3363) * h34 + (4687/10089) * h35 + (766711/5700) * he
  · linear_combination
      (3/115) * h0 + (21/230) * h1 + (9/115) * h2 + (9/115) * h6 + (41/230) * h8 +
      (1/46) * h9 + (27/92) * h10 + (3/92) * h11 + (38/115) * h15 + (1/23) * h17 +
      (5/23) * h19 + (1/23) * h22 + (1/46) * h24 + (7/46) * h25 + (1/46) * h27 +
      (9/23) * h29 + (1) * h30 + (1) * h31 + (2/23) * h32 + (2/23) * h33 +
      (8/23) * h34 + (1/23) * h35 + (63591/575) * he

private theorem gap15_20 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 4 - y 9| ≤ 93/25*(60*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/6) * h0 + (1/6) * h4 + (1/6) * h5 + (1/6) * h8 + (1/6) * h22 +
      (1/6) * h23 + (1) * h28 + (2/3) * h32 + (2/3) * h33 + (1) * h34 +
      (4651/30) * he
  · linear_combination
      (19/270) * h0 + (22/135) * h1 + (7/45) * h2 + (7/45) * h6 + (317/2160) * h8 +
      (29/144) * h9 + (23/72) * h11 + (307/2160) * h15 + (13/48) * h17 + (25/72) * h19 +
      (5/36) * h22 + (37/144) * h24 + (43/144) * h25 + (19/144) * h26 + (29/144) * h27 +
      (1/9) * h28 + (2/3) * h29 + (43/36) * h30 + (43/36) * h31 + (29/36) * h32 +
      (29/36) * h33 + (7/9) * h35 + (257/180) * he

private theorem gap15_21 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 4 - y 10| ≤ 93/25*(68*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/6) * h0 + (1/6) * h4 + (1/6) * h5 + (1/6) * h8 + (1/6) * h22 +
      (1/6) * h23 + (1) * h28 + (2/3) * h32 + (2/3) * h33 + (1) * h35 +
      (27719/150) * he
  · linear_combination
      (1/6) * h1 + (1/4) * h2 + (1/12) * h3 + (1/4) * h6 + (1/12) * h7 +
      (3/8) * h8 + (1/8) * h9 + (5/12) * h11 + (13/24) * h15 + (1/8) * h17 +
      (5/12) * h19 + (5/24) * h24 + (5/24) * h25 + (1/8) * h26 + (1/8) * h27 +
      (1) * h29 + (11/6) * h30 + (11/6) * h31 + (1/2) * h32 + (1/2) * h33 +
      (1) * h34 + (469/150) * he

private theorem gap16_19 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 5 - y 8| ≤ 93/25*(59*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (385/2242) * h1 + (411/4484) * h2 + (137/4484) * h3 + (124/1121) * h4 + (287/6726) * h5 +
      (868/10089) * h6 + (16/1121) * h9 + (64/3363) * h11 + (307/2242) * h17 + (229/3363) * h19 +
      (93/2242) * h22 + (395/6726) * h24 + (467/10089) * h25 + (929/6726) * h26 + (140/1121) * h27 +
      (8659/10089) * h29 + (224/3363) * h30 + (224/3363) * h31 + (808/1121) * h32 + (808/1121) * h33 +
      (4687/10089) * h34 + (1324/3363) * h35 + (766711/5700) * he
  · linear_combination
      (21/230) * h0 + (3/115) * h1 + (9/115) * h2 + (9/115) * h6 + (38/115) * h8 +
      (1/23) * h9 + (5/23) * h11 + (41/230) * h15 + (1/46) * h17 + (27/92) * h18 +
      (3/92) * h19 + (1/23) * h23 + (7/46) * h24 + (1/46) * h25 + (1/46) * h26 +
      (9/23) * h28 + (1) * h30 + (1) * h31 + (2/23) * h32 + (2/23) * h33 +
      (1/23) * h34 + (8/23) * h35 + (63591/575) * he

private theorem gap16_20 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 5 - y 9| ≤ 93/25*(68*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/6) * h1 + (1/6) * h4 + (1/6) * h5 + (1/6) * h15 + (1/6) * h22 +
      (1/6) * h23 + (1) * h29 + (2/3) * h32 + (2/3) * h33 + (1) * h34 +
      (27719/150) * he
  · linear_combination
      (1/6) * h0 + (1/4) * h2 + (1/12) * h3 + (1/4) * h6 + (1/12) * h7 +
      (13/24) * h8 + (1/8) * h9 + (5/12) * h11 + (3/8) * h15 + (1/8) * h17 +
      (5/12) * h19 + (5/24) * h24 + (5/24) * h25 + (1/8) * h26 + (1/8) * h27 +
      (1) * h28 + (11/6) * h30 + (11/6) * h31 + (1/2) * h32 + (1/2) * h33 +
      (1) * h35 + (469/150) * he

private theorem gap16_21 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 5 - y 10| ≤ 93/25*(60*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (1/6) * h1 + (1/6) * h4 + (1/6) * h5 + (1/6) * h15 + (1/6) * h22 +
      (1/6) * h23 + (1) * h29 + (2/3) * h32 + (2/3) * h33 + (1) * h35 +
      (4651/30) * he
  · linear_combination
      (22/135) * h0 + (19/270) * h1 + (7/45) * h2 + (7/45) * h6 + (307/2160) * h8 +
      (13/48) * h9 + (25/72) * h11 + (317/2160) * h15 + (29/144) * h17 + (23/72) * h19 +
      (5/36) * h23 + (43/144) * h24 + (37/144) * h25 + (29/144) * h26 + (19/144) * h27 +
      (2/3) * h28 + (1/9) * h29 + (43/36) * h30 + (43/36) * h31 + (29/36) * h32 +
      (29/36) * h33 + (7/9) * h34 + (257/180) * he

private theorem gap19_20 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h8 : -56*E ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h21 : -100*E ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9)
    (h22 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 8 - y 9| ≤ 93/25*(68*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (12107/210288) * h0 + (4229/48528) * h1 + (6349/70096) * h2 + (11173/1261728) * h4 + (2749/140192) * h5 +
      (17055/70096) * h6 + (30263/315432) * h7 + (16451/420576) * h9 + (14149/105144) * h10 + (9805/105144) * h13 +
      (11363/420576) * h17 + (6271/35048) * h18 + (30263/315432) * h20 + (1961/26286) * h21 + (2879/17524) * h28 +
      (10723/17524) * h29 + (9613/210288) * h30 + (9613/210288) * h31 + (165127/210288) * h32 + (165127/210288) * h33 +
      (6801/8762) * h34 + (445192381/2628600) * he
  · linear_combination
      (445/4044) * h0 + (389/4044) * h1 + (1519/6066) * h2 + (137/2022) * h3 + (139/1011) * h6 +
      (259/8088) * h8 + (1769/8088) * h9 + (323/1348) * h11 + (937/4044) * h17 + (165/674) * h19 +
      (35/1348) * h22 + (1385/6066) * h24 + (393/2696) * h25 + (208/1011) * h26 + (1769/8088) * h27 +
      (3433/6066) * h28 + (611/2022) * h29 + (769/1011) * h30 + (769/1011) * h31 + (1769/2022) * h32 +
      (1769/2022) * h33 + (2633/3033) * h35 + (3586103/50550) * he

private theorem gap19_21 (x y : Fin 11 → ℝ) (E : ℝ) (he : 0 ≤ E)
    (h0 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2)
    (h1 : -59*E ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3)
    (h2 : -59*E ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4)
    (h3 : -60*E ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9)
    (h4 : -91*E ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5)
    (h5 : -91*E ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6)
    (h6 : -59*E ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8)
    (h7 : -60*E ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5)
    (h9 : -81*E ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4)
    (h10 : -62*E ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8)
    (h11 : -100*E ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10)
    (h13 : -78*E ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6)
    (h14 : -100*E ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8)
    (h15 : -56*E ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4)
    (h17 : -81*E ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6)
    (h18 : -62*E ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5)
    (h19 : -100*E ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5)
    (h20 : -78*E ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10)
    (h23 : -56*E ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7)
    (h24 : -68*E ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8)
    (h25 : -68*E ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9)
    (h26 : -69*E ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10)
    (h27 : -69*E ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8)
    (h28 : 0 ≤ y 0)
    (h29 : 0 ≤ y 1)
    (h30 : 0 ≤ x 2)
    (h31 : x 3 ≤ 0)
    (h32 : 0 ≤ x 6)
    (h33 : x 7 ≤ 0)
    (h34 : y 9 ≤ 0)
    (h35 : y 10 ≤ 0)
    : |y 8 - y 10| ≤ 93/25*(68*E) := by
  apply abs_le.mpr
  constructor
  · linear_combination
      (4229/48528) * h0 + (12107/210288) * h1 + (17055/70096) * h2 + (30263/315432) * h3 + (2749/140192) * h4 +
      (11173/1261728) * h5 + (6349/70096) * h6 + (11363/420576) * h9 + (6271/35048) * h10 + (30263/315432) * h13 +
      (1961/26286) * h14 + (16451/420576) * h17 + (14149/105144) * h18 + (9805/105144) * h20 + (10723/17524) * h28 +
      (2879/17524) * h29 + (9613/210288) * h30 + (9613/210288) * h31 + (165127/210288) * h32 + (165127/210288) * h33 +
      (6801/8762) * h35 + (445192381/2628600) * he
  · linear_combination
      (389/4044) * h0 + (445/4044) * h1 + (139/1011) * h2 + (1519/6066) * h6 + (137/2022) * h7 +
      (937/4044) * h9 + (165/674) * h11 + (259/8088) * h15 + (1769/8088) * h17 + (323/1348) * h19 +
      (35/1348) * h23 + (393/2696) * h24 + (1385/6066) * h25 + (1769/8088) * h26 + (208/1011) * h27 +
      (611/2022) * h28 + (3433/6066) * h29 + (769/1011) * h30 + (769/1011) * h31 + (1769/2022) * h32 +
      (1769/2022) * h33 + (2633/3033) * h34 + (3586103/50550) * he

/-- Each contact can translate its own error box. Its half-widths
correspond to 1/45 in each coordinate of the unit square. -/
theorem weighted_exclusion (x y : Fin 11 → ℝ)
    (hb : InBox (fun i => X i + x i) (fun i => Y i + y i))
    (hm : Competitive (fun i => X i + x i) (fun i => Y i + y i))
    (localBox : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
      D (X i) (Y i) (X j) (Y j) (X k) (Y k) = 4 →
      ∃ p q : ℝ, |x i-p| ≤ 2/15 ∧ |x j-p| ≤ 2/15 ∧ |x k-p| ≤ 2/15 ∧
        |y i-q| ≤ 1/5 ∧ |y j-q| ≤ 1/5 ∧ |y k-q| ≤ 1/5) :
    ∀ i, x i = 0 ∧ y i = 0 := by
  obtain ⟨E, he, least⟩ := (bothRay (bothRay (bothRay (bothRay 
    (oneRay 59 ((0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2) (by norm_num)) (bothRay 
    (oneRay 59 ((0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3) (by norm_num)) 
    (oneRay 59 ((7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4) (by norm_num)))) (bothRay (bothRay 
    (oneRay 60 ((4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9) (by norm_num)) 
    (oneRay 91 ((6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5) (by norm_num))) (bothRay 
    (oneRay 91 ((4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6) (by norm_num)) 
    (oneRay 59 ((4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8) (by norm_num))))) (bothRay (bothRay 
    (oneRay 60 ((9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5) (by norm_num)) (bothRay 
    (oneRay 56 ((4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4) (by norm_num)) 
    (oneRay 81 ((6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4) (by norm_num)))) (bothRay (bothRay 
    (oneRay 62 ((4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8) (by norm_num)) 
    (oneRay 100 ((4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10) (by norm_num))) (bothRay 
    (oneRay 81 ((4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7) (by norm_num)) 
    (oneRay 78 ((9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6) (by norm_num)))))) (bothRay (bothRay (bothRay 
    (oneRay 100 ((9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8) (by norm_num)) (bothRay 
    (oneRay 56 ((4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4) (by norm_num)) 
    (oneRay 81 ((6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4) (by norm_num)))) (bothRay (bothRay 
    (oneRay 81 ((4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6) (by norm_num)) 
    (oneRay 62 ((7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5) (by norm_num))) (bothRay 
    (oneRay 100 ((9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5) (by norm_num)) 
    (oneRay 78 ((6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10) (by norm_num))))) (bothRay (bothRay 
    (oneRay 100 ((7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9) (by norm_num)) (bothRay 
    (oneRay 56 ((4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6) (by norm_num)) 
    (oneRay 56 ((4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7) (by norm_num)))) (bothRay (bothRay 
    (oneRay 68 ((9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8) (by norm_num)) 
    (oneRay 68 ((7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9) (by norm_num))) (bothRay 
    (oneRay 69 ((7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10) (by norm_num)) 
    (oneRay 69 ((9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8) (by norm_num)))))))
  obtain ⟨⟨⟨⟨h0, ⟨h1, h2⟩⟩, ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩⟩, ⟨⟨h7, ⟨h8, h9⟩⟩, ⟨⟨h10, h11⟩, ⟨h12, h13⟩⟩⟩⟩, ⟨⟨⟨h14, ⟨h15, h16⟩⟩, ⟨⟨h17, h18⟩, ⟨h19, h20⟩⟩⟩, ⟨⟨h21, ⟨h22, h23⟩⟩, ⟨⟨h24, h25⟩, ⟨h26, h27⟩⟩⟩⟩⟩ := (least E he).mpr (le_refl _)
  have h28 : 0 ≤ y 0 := by
    have h : 0 ≤ 0 + y 0 := (hb 0).2.1
    linarith only [h]
  have h29 : 0 ≤ y 1 := by
    have h : 0 ≤ 0 + y 1 := (hb 1).2.1
    linarith only [h]
  have h30 : 0 ≤ x 2 := by
    have h : 0 ≤ 0 + x 2 := (hb 2).1.1
    linarith only [h]
  have h31 : x 3 ≤ 0 := by
    have h : 6 + x 3 ≤ 6 := (hb 3).1.2
    linarith only [h]
  have h32 : 0 ≤ x 6 := by
    have h : 0 ≤ 0 + x 6 := (hb 6).1.1
    linarith only [h]
  have h33 : x 7 ≤ 0 := by
    have h : 6 + x 7 ≤ 6 := (hb 7).1.2
    linarith only [h]
  have h34 : y 9 ≤ 0 := by
    have h : 9 + y 9 ≤ 9 := (hb 9).2.2
    linarith only [h]
  have h35 : y 10 ≤ 0 := by
    have h : 9 + y 10 ≤ 9 := (hb 10).2.2
    linarith only [h]
  have improve : E ≤ 124/125*E := by
    apply (least _ (mul_nonneg (by norm_num) he)).mp
    refine ⟨⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩, ⟨⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩⟩
    · have hd : D (X 0) (Y 0) (X 1) (Y 1) (X 2) (Y 2) = 4 := by
        change D 2 0 4 0 0 2 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 0 1 2 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 0).1 (goldBox 1).1 (goldBox 2).1
        (hb 0).2 (hb 1).2 (hb 2).2 a b c u v z hd
        (hm 0 1 2 (by decide) (by decide) (by decide))
      change 0 ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 2 + (0-4)*y 0 + (2-0)*y 1 + (4-2)*y 2 + D (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) at pos
      have g0 : |x 0 - x 1| ≤ 62/25*(59*E) := by
        exact gap0_1 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 1 - x 2| ≤ 62/25*(59*E) := by
        exact gap1_2 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 2 - x 0| ≤ 62/25*(59*E) := by
        rw [abs_sub_comm]
        exact gap0_2 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h17 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 0) (Y 0) (X 1) (Y 1) (X 3) (Y 3) = 4 := by
        change D 2 0 4 0 6 2 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 0 1 3 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 0).1 (goldBox 1).1 (goldBox 3).1
        (hb 0).2 (hb 1).2 (hb 3).2 a b c u v z hd
        (hm 0 1 3 (by decide) (by decide) (by decide))
      change 0 ≤ (0-2)*x 0 + (2-0)*x 1 + (0-0)*x 3 + (6-4)*y 0 + (2-6)*y 1 + (4-2)*y 3 + D (x 0) (y 0) (x 1) (y 1) (x 3) (y 3) at pos
      have g0 : |x 0 - x 1| ≤ 62/25*(59*E) := by
        exact gap0_1 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 1 - x 3| ≤ 62/25*(59*E) := by
        exact gap1_3 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h18 h19 h20 h21 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 3 - x 0| ≤ 62/25*(59*E) := by
        rw [abs_sub_comm]
        exact gap0_3 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 0) (Y 0) (X 8) (Y 8) (X 4) (Y 4) = 4 := by
        change D 2 0 3 7 2 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 0 8 4 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 0).1 (goldBox 8).1 (goldBox 4).1
        (hb 0).2 (hb 8).2 (hb 4).2 a b c u v z hd
        (hm 0 8 4 (by decide) (by decide) (by decide))
      change 0 ≤ (7-4)*x 0 + (4-0)*x 8 + (0-7)*x 4 + (2-3)*y 0 + (2-2)*y 8 + (3-2)*y 4 + D (x 0) (y 0) (x 8) (y 8) (x 4) (y 4) at pos
      have g0 : |y 0 - y 8| ≤ 93/25*(59*E) := by
        exact gap11_19 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 8 - y 4| ≤ 93/25*(59*E) := by
        rw [abs_sub_comm]
        exact gap15_19 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 4 - y 0| ≤ 93/25*(59*E) := by
        rw [abs_sub_comm]
        exact gap11_15 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 0) (Y 0) (X 4) (Y 4) (X 9) (Y 9) = 4 := by
        change D 2 0 2 4 1 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 0 4 9 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 0).1 (goldBox 4).1 (goldBox 9).1
        (hb 0).2 (hb 4).2 (hb 9).2 a b c u v z hd
        (hm 0 4 9 (by decide) (by decide) (by decide))
      change 0 ≤ (4-9)*x 0 + (9-0)*x 4 + (0-4)*x 9 + (1-2)*y 0 + (2-1)*y 4 + (2-2)*y 9 + D (x 0) (y 0) (x 4) (y 4) (x 9) (y 9) at pos
      have g0 : |y 0 - y 4| ≤ 93/25*(60*E) := by
        linarith only [he, gap11_15 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |y 4 - y 9| ≤ 93/25*(60*E) := by
        exact gap15_20 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 9 - y 0| ≤ 93/25*(60*E) := by
        rw [abs_sub_comm]
        exact gap11_20 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h10 h15 h17 h18 h19 h26 h27 h28 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 0) (Y 0) (X 7) (Y 7) (X 5) (Y 5) = 4 := by
        change D 2 0 6 6 4 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 0 7 5 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 0).1 (goldBox 7).1 (goldBox 5).1
        (hb 0).2 (hb 7).2 (hb 5).2 a b c u v z hd
        (hm 0 7 5 (by decide) (by decide) (by decide))
      change 0 ≤ (6-4)*x 0 + (4-0)*x 7 + (0-6)*x 5 + (4-6)*y 0 + (2-4)*y 7 + (6-2)*y 5 + D (x 0) (y 0) (x 7) (y 7) (x 5) (y 5) at pos
      have g0 : |x 0 - x 7| ≤ 62/25*(91*E) := by
        exact gap0_7 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 7 - x 5| ≤ 62/25*(91*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap5_7 x y E he h0 h1 h2 h3 h4 h6 h8 h9 h11 h13 h17 h18 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 5 - x 0| ≤ 62/25*(91*E) := by
        rw [abs_sub_comm]
        exact gap0_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h13 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 1) (Y 1) (X 4) (Y 4) (X 6) (Y 6) = 4 := by
        change D 4 0 2 4 0 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 1 4 6 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 1).1 (goldBox 4).1 (goldBox 6).1
        (hb 1).2 (hb 4).2 (hb 6).2 a b c u v z hd
        (hm 1 4 6 (by decide) (by decide) (by decide))
      change 0 ≤ (4-6)*x 1 + (6-0)*x 4 + (0-4)*x 6 + (0-2)*y 1 + (4-0)*y 4 + (2-4)*y 6 + D (x 1) (y 1) (x 4) (y 4) (x 6) (y 6) at pos
      have g0 : |x 1 - x 4| ≤ 62/25*(91*E) := by
        exact gap1_4 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h15 h18 h19 h20 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 4 - x 6| ≤ 62/25*(91*E) := by
        linarith only [he, gap4_6 x y E he h0 h1 h2 h5 h6 h7 h9 h10 h11 h13 h15 h17 h18 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 6 - x 1| ≤ 62/25*(91*E) := by
        rw [abs_sub_comm]
        exact gap1_6 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 1) (Y 1) (X 5) (Y 5) (X 8) (Y 8) = 4 := by
        change D 4 0 4 4 3 7 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 1 5 8 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 1).1 (goldBox 5).1 (goldBox 8).1
        (hb 1).2 (hb 5).2 (hb 8).2 a b c u v z hd
        (hm 1 5 8 (by decide) (by decide) (by decide))
      change 0 ≤ (4-7)*x 1 + (7-0)*x 5 + (0-4)*x 8 + (3-4)*y 1 + (4-3)*y 5 + (4-4)*y 8 + D (x 1) (y 1) (x 5) (y 5) (x 8) (y 8) at pos
      have g0 : |y 1 - y 5| ≤ 93/25*(59*E) := by
        exact gap12_16 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 5 - y 8| ≤ 93/25*(59*E) := by
        exact gap16_19 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h11 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 8 - y 1| ≤ 93/25*(59*E) := by
        rw [abs_sub_comm]
        exact gap12_19 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 1) (Y 1) (X 10) (Y 10) (X 5) (Y 5) = 4 := by
        change D 4 0 5 9 4 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 1 10 5 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 1).1 (goldBox 10).1 (goldBox 5).1
        (hb 1).2 (hb 10).2 (hb 5).2 a b c u v z hd
        (hm 1 10 5 (by decide) (by decide) (by decide))
      change 0 ≤ (9-4)*x 1 + (4-0)*x 10 + (0-9)*x 5 + (4-5)*y 1 + (4-4)*y 10 + (5-4)*y 5 + D (x 1) (y 1) (x 10) (y 10) (x 5) (y 5) at pos
      have g0 : |y 1 - y 10| ≤ 93/25*(60*E) := by
        exact gap12_21 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h15 h17 h18 h26 h27 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 10 - y 5| ≤ 93/25*(60*E) := by
        rw [abs_sub_comm]
        exact gap16_21 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 5 - y 1| ≤ 93/25*(60*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap12_16 x y E he h0 h1 h2 h4 h5 h6 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 5) (Y 5) (X 4) (Y 4) = 4 := by
        change D 0 2 4 4 2 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 5 4 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 5).1 (goldBox 4).1
        (hb 2).2 (hb 5).2 (hb 4).2 a b c u v z hd
        (hm 2 5 4 (by decide) (by decide) (by decide))
      change 0 ≤ (4-4)*x 2 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 2 + (0-2)*y 5 + (4-0)*y 4 + D (x 2) (y 2) (x 5) (y 5) (x 4) (y 4) at pos
      have g0 : |x 2 - x 5| ≤ 62/25*(56*E) := by
        exact gap2_5 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 5 - x 4| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap4_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h21 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 4 - x 2| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap2_4 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h16 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 7) (Y 7) (X 4) (Y 4) = 4 := by
        change D 0 2 6 6 2 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 7 4 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 7).1 (goldBox 4).1
        (hb 2).2 (hb 7).2 (hb 4).2 a b c u v z hd
        (hm 2 7 4 (by decide) (by decide) (by decide))
      change 0 ≤ (6-4)*x 2 + (4-2)*x 7 + (2-6)*x 4 + (2-6)*y 2 + (0-2)*y 7 + (6-0)*y 4 + D (x 2) (y 2) (x 7) (y 7) (x 4) (y 4) at pos
      have g0 : |x 2 - x 7| ≤ 62/25*(81*E) := by
        exact gap2_7 x y E he h0 h1 h2 h4 h5 h6 h9 h10 h11 h17 h18 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 7 - x 4| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap4_7 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 4 - x 2| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap2_4 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h16 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 4) (Y 4) (X 8) (Y 8) = 4 := by
        change D 0 2 2 4 3 7 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 4 8 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 4).1 (goldBox 8).1
        (hb 2).2 (hb 4).2 (hb 8).2 a b c u v z hd
        (hm 2 4 8 (by decide) (by decide) (by decide))
      change 0 ≤ (4-7)*x 2 + (7-2)*x 4 + (2-4)*x 8 + (3-2)*y 2 + (0-3)*y 4 + (2-0)*y 8 + D (x 2) (y 2) (x 4) (y 4) (x 8) (y 8) at pos
      have g0 : |y 2 - y 4| ≤ 93/25*(62*E) := by
        exact gap13_15 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 4 - y 8| ≤ 93/25*(62*E) := by
        linarith only [he, gap15_19 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 8 - y 2| ≤ 93/25*(62*E) := by
        rw [abs_sub_comm]
        exact gap13_19 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 4) (Y 4) (X 10) (Y 10) = 4 := by
        change D 0 2 2 4 5 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 4 10 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 4).1 (goldBox 10).1
        (hb 2).2 (hb 4).2 (hb 10).2 a b c u v z hd
        (hm 2 4 10 (by decide) (by decide) (by decide))
      change 0 ≤ (4-9)*x 2 + (9-2)*x 4 + (2-4)*x 10 + (5-2)*y 2 + (0-5)*y 4 + (2-0)*y 10 + D (x 2) (y 2) (x 4) (y 4) (x 10) (y 10) at pos
      have g0 : |y 2 - y 4| ≤ 93/25*(100*E) := by
        linarith only [he, gap13_15 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |y 4 - y 10| ≤ 93/25*(100*E) := by
        linarith only [he, gap15_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 10 - y 2| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        exact gap13_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h23 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 5) (Y 5) (X 7) (Y 7) = 4 := by
        change D 0 2 4 4 6 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 5 7 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 5).1 (goldBox 7).1
        (hb 2).2 (hb 5).2 (hb 7).2 a b c u v z hd
        (hm 2 5 7 (by decide) (by decide) (by decide))
      change 0 ≤ (4-6)*x 2 + (6-2)*x 5 + (2-4)*x 7 + (6-4)*y 2 + (0-6)*y 5 + (4-0)*y 7 + D (x 2) (y 2) (x 5) (y 5) (x 7) (y 7) at pos
      have g0 : |x 2 - x 5| ≤ 62/25*(81*E) := by
        linarith only [he, gap2_5 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |x 5 - x 7| ≤ 62/25*(81*E) := by
        linarith only [he, gap5_7 x y E he h0 h1 h2 h3 h4 h6 h8 h9 h11 h13 h17 h18 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 7 - x 2| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        exact gap2_7 x y E he h0 h1 h2 h4 h5 h6 h9 h10 h11 h17 h18 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 9) (Y 9) (X 6) (Y 6) = 4 := by
        change D 0 2 1 9 0 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 9 6 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 9).1 (goldBox 6).1
        (hb 2).2 (hb 9).2 (hb 6).2 a b c u v z hd
        (hm 2 9 6 (by decide) (by decide) (by decide))
      change 0 ≤ (9-6)*x 2 + (6-2)*x 9 + (2-9)*x 6 + (0-1)*y 2 + (0-0)*y 9 + (1-0)*y 6 + D (x 2) (y 2) (x 9) (y 9) (x 6) (y 6) at pos
      have g0 : |x 2 - x 9| ≤ 62/25*(78*E) := by
        exact gap2_9 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 9 - x 6| ≤ 62/25*(78*E) := by
        rw [abs_sub_comm]
        exact gap6_9 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 6 - x 2| ≤ 62/25*(78*E) := by
        rw [abs_sub_comm]
        exact gap2_6 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h15 h16 h17 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 2) (Y 2) (X 10) (Y 10) (X 8) (Y 8) = 4 := by
        change D 0 2 5 9 3 7 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 2 10 8 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 2).1 (goldBox 10).1 (goldBox 8).1
        (hb 2).2 (hb 10).2 (hb 8).2 a b c u v z hd
        (hm 2 10 8 (by decide) (by decide) (by decide))
      change 0 ≤ (9-7)*x 2 + (7-2)*x 10 + (2-9)*x 8 + (3-5)*y 2 + (0-3)*y 10 + (5-0)*y 8 + D (x 2) (y 2) (x 10) (y 10) (x 8) (y 8) at pos
      have g0 : |y 2 - y 10| ≤ 93/25*(100*E) := by
        exact gap13_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h23 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 10 - y 8| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap19_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 8 - y 2| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap13_19 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 5) (Y 5) (X 4) (Y 4) = 4 := by
        change D 6 2 4 4 2 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 5 4 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 5).1 (goldBox 4).1
        (hb 3).2 (hb 5).2 (hb 4).2 a b c u v z hd
        (hm 3 5 4 (by decide) (by decide) (by decide))
      change 0 ≤ (4-4)*x 3 + (4-2)*x 5 + (2-4)*x 4 + (2-4)*y 3 + (6-2)*y 5 + (4-6)*y 4 + D (x 3) (y 3) (x 5) (y 5) (x 4) (y 4) at pos
      have g0 : |x 3 - x 5| ≤ 62/25*(56*E) := by
        exact gap3_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h15 h17 h18 h19 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 5 - x 4| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap4_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h21 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 4 - x 3| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap3_4 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 6) (Y 6) (X 4) (Y 4) = 4 := by
        change D 6 2 0 6 2 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 6 4 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 6).1 (goldBox 4).1
        (hb 3).2 (hb 6).2 (hb 4).2 a b c u v z hd
        (hm 3 6 4 (by decide) (by decide) (by decide))
      change 0 ≤ (6-4)*x 3 + (4-2)*x 6 + (2-6)*x 4 + (2-0)*y 3 + (6-2)*y 6 + (0-6)*y 4 + D (x 3) (y 3) (x 6) (y 6) (x 4) (y 4) at pos
      have g0 : |x 3 - x 6| ≤ 62/25*(81*E) := by
        exact gap3_6 x y E he h0 h1 h2 h4 h5 h6 h9 h10 h11 h17 h18 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 6 - x 4| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap4_6 x y E he h0 h1 h2 h5 h6 h7 h9 h10 h11 h13 h15 h17 h18 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 4 - x 3| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap3_4 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 5) (Y 5) (X 6) (Y 6) = 4 := by
        change D 6 2 4 4 0 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 5 6 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 5).1 (goldBox 6).1
        (hb 3).2 (hb 5).2 (hb 6).2 a b c u v z hd
        (hm 3 5 6 (by decide) (by decide) (by decide))
      change 0 ≤ (4-6)*x 3 + (6-2)*x 5 + (2-4)*x 6 + (0-4)*y 3 + (6-0)*y 5 + (4-6)*y 6 + D (x 3) (y 3) (x 5) (y 5) (x 6) (y 6) at pos
      have g0 : |x 3 - x 5| ≤ 62/25*(81*E) := by
        linarith only [he, gap3_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h15 h17 h18 h19 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |x 5 - x 6| ≤ 62/25*(81*E) := by
        linarith only [he, gap5_6 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h9 h11 h13 h15 h17 h18 h19 h20 h21 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |x 6 - x 3| ≤ 62/25*(81*E) := by
        rw [abs_sub_comm]
        exact gap3_6 x y E he h0 h1 h2 h4 h5 h6 h9 h10 h11 h17 h18 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 8) (Y 8) (X 5) (Y 5) = 4 := by
        change D 6 2 3 7 4 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 8 5 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 8).1 (goldBox 5).1
        (hb 3).2 (hb 8).2 (hb 5).2 a b c u v z hd
        (hm 3 8 5 (by decide) (by decide) (by decide))
      change 0 ≤ (7-4)*x 3 + (4-2)*x 8 + (2-7)*x 5 + (4-3)*y 3 + (6-4)*y 8 + (3-6)*y 5 + D (x 3) (y 3) (x 8) (y 8) (x 5) (y 5) at pos
      have g0 : |y 3 - y 8| ≤ 93/25*(62*E) := by
        exact gap14_19 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 8 - y 5| ≤ 93/25*(62*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap16_19 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h11 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 5 - y 3| ≤ 93/25*(62*E) := by
        rw [abs_sub_comm]
        exact gap14_16 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 9) (Y 9) (X 5) (Y 5) = 4 := by
        change D 6 2 1 9 4 4 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 9 5 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 9).1 (goldBox 5).1
        (hb 3).2 (hb 9).2 (hb 5).2 a b c u v z hd
        (hm 3 9 5 (by decide) (by decide) (by decide))
      change 0 ≤ (9-4)*x 3 + (4-2)*x 9 + (2-9)*x 5 + (4-1)*y 3 + (6-4)*y 9 + (1-6)*y 5 + D (x 3) (y 3) (x 9) (y 9) (x 5) (y 5) at pos
      have g0 : |y 3 - y 9| ≤ 93/25*(100*E) := by
        exact gap14_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h22 h24 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 9 - y 5| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap16_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 5 - y 3| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap14_16 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h15 h17 h18 h19 h20 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 7) (Y 7) (X 10) (Y 10) = 4 := by
        change D 6 2 6 6 5 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 7 10 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 7).1 (goldBox 10).1
        (hb 3).2 (hb 7).2 (hb 10).2 a b c u v z hd
        (hm 3 7 10 (by decide) (by decide) (by decide))
      change 0 ≤ (6-9)*x 3 + (9-2)*x 7 + (2-6)*x 10 + (5-6)*y 3 + (6-5)*y 7 + (6-6)*y 10 + D (x 3) (y 3) (x 7) (y 7) (x 10) (y 10) at pos
      have g0 : |x 3 - x 7| ≤ 62/25*(78*E) := by
        exact gap3_7 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h15 h16 h17 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 7 - x 10| ≤ 62/25*(78*E) := by
        exact gap7_10 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 10 - x 3| ≤ 62/25*(78*E) := by
        rw [abs_sub_comm]
        exact gap3_10 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 3) (Y 3) (X 8) (Y 8) (X 9) (Y 9) = 4 := by
        change D 6 2 3 7 1 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 3 8 9 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 3).1 (goldBox 8).1 (goldBox 9).1
        (hb 3).2 (hb 8).2 (hb 9).2 a b c u v z hd
        (hm 3 8 9 (by decide) (by decide) (by decide))
      change 0 ≤ (7-9)*x 3 + (9-2)*x 8 + (2-7)*x 9 + (1-3)*y 3 + (6-1)*y 8 + (3-6)*y 9 + D (x 3) (y 3) (x 8) (y 8) (x 9) (y 9) at pos
      have g0 : |y 3 - y 8| ≤ 93/25*(100*E) := by
        linarith only [he, gap14_19 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |y 8 - y 9| ≤ 93/25*(100*E) := by
        linarith only [he, gap19_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h17 h18 h19 h20 h21 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g2 : |y 9 - y 3| ≤ 93/25*(100*E) := by
        rw [abs_sub_comm]
        exact gap14_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h22 h24 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 4) (Y 4) (X 5) (Y 5) (X 6) (Y 6) = 4 := by
        change D 2 4 4 4 0 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 4 5 6 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 4).1 (goldBox 5).1 (goldBox 6).1
        (hb 4).2 (hb 5).2 (hb 6).2 a b c u v z hd
        (hm 4 5 6 (by decide) (by decide) (by decide))
      change 0 ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 6 + (0-4)*y 4 + (2-0)*y 5 + (4-2)*y 6 + D (x 4) (y 4) (x 5) (y 5) (x 6) (y 6) at pos
      have g0 : |x 4 - x 5| ≤ 62/25*(56*E) := by
        exact gap4_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h21 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 5 - x 6| ≤ 62/25*(56*E) := by
        exact gap5_6 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h9 h11 h13 h15 h17 h18 h19 h20 h21 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 6 - x 4| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap4_6 x y E he h0 h1 h2 h5 h6 h7 h9 h10 h11 h13 h15 h17 h18 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 4) (Y 4) (X 5) (Y 5) (X 7) (Y 7) = 4 := by
        change D 2 4 4 4 6 6 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 4 5 7 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 4).1 (goldBox 5).1 (goldBox 7).1
        (hb 4).2 (hb 5).2 (hb 7).2 a b c u v z hd
        (hm 4 5 7 (by decide) (by decide) (by decide))
      change 0 ≤ (4-6)*x 4 + (6-4)*x 5 + (4-4)*x 7 + (6-4)*y 4 + (2-6)*y 5 + (4-2)*y 7 + D (x 4) (y 4) (x 5) (y 5) (x 7) (y 7) at pos
      have g0 : |x 4 - x 5| ≤ 62/25*(56*E) := by
        exact gap4_5 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h21 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 5 - x 7| ≤ 62/25*(56*E) := by
        exact gap5_7 x y E he h0 h1 h2 h3 h4 h6 h8 h9 h11 h13 h17 h18 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 7 - x 4| ≤ 62/25*(56*E) := by
        rw [abs_sub_comm]
        exact gap4_7 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 4) (Y 4) (X 10) (Y 10) (X 8) (Y 8) = 4 := by
        change D 2 4 5 9 3 7 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 4 10 8 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 4).1 (goldBox 10).1 (goldBox 8).1
        (hb 4).2 (hb 10).2 (hb 8).2 a b c u v z hd
        (hm 4 10 8 (by decide) (by decide) (by decide))
      change 0 ≤ (9-7)*x 4 + (7-4)*x 10 + (4-9)*x 8 + (3-5)*y 4 + (2-3)*y 10 + (5-2)*y 8 + D (x 4) (y 4) (x 10) (y 10) (x 8) (y 8) at pos
      have g0 : |y 4 - y 10| ≤ 93/25*(68*E) := by
        exact gap15_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |y 10 - y 8| ≤ 93/25*(68*E) := by
        rw [abs_sub_comm]
        exact gap19_21 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h13 h14 h15 h17 h18 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 8 - y 4| ≤ 93/25*(68*E) := by
        rw [abs_sub_comm]
        linarith only [he, gap15_19 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 5) (Y 5) (X 8) (Y 8) (X 9) (Y 9) = 4 := by
        change D 4 4 3 7 1 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 5 8 9 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 5).1 (goldBox 8).1 (goldBox 9).1
        (hb 5).2 (hb 8).2 (hb 9).2 a b c u v z hd
        (hm 5 8 9 (by decide) (by decide) (by decide))
      change 0 ≤ (7-9)*x 5 + (9-4)*x 8 + (4-7)*x 9 + (1-3)*y 5 + (4-1)*y 8 + (3-4)*y 9 + D (x 5) (y 5) (x 8) (y 8) (x 9) (y 9) at pos
      have g0 : |y 5 - y 8| ≤ 93/25*(68*E) := by
        linarith only [he, gap16_19 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h11 h15 h17 h18 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35]
      have g1 : |y 8 - y 9| ≤ 93/25*(68*E) := by
        exact gap19_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h17 h18 h19 h20 h21 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |y 9 - y 5| ≤ 93/25*(68*E) := by
        rw [abs_sub_comm]
        exact gap16_20 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 h15 h17 h19 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallY a b c g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 6) (Y 6) (X 8) (Y 8) (X 10) (Y 10) = 4 := by
        change D 0 6 3 7 5 9 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 6 8 10 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 6).1 (goldBox 8).1 (goldBox 10).1
        (hb 6).2 (hb 8).2 (hb 10).2 a b c u v z hd
        (hm 6 8 10 (by decide) (by decide) (by decide))
      change 0 ≤ (7-9)*x 6 + (9-6)*x 8 + (6-7)*x 10 + (5-3)*y 6 + (0-5)*y 8 + (3-0)*y 10 + D (x 6) (y 6) (x 8) (y 8) (x 10) (y 10) at pos
      have g0 : |x 6 - x 8| ≤ 62/25*(69*E) := by
        exact gap6_8 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 8 - x 10| ≤ 62/25*(69*E) := by
        exact gap8_10 x y E he h0 h1 h2 h3 h5 h6 h7 h8 h9 h11 h13 h15 h17 h19 h20 h22 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 10 - x 6| ≤ 62/25*(69*E) := by
        rw [abs_sub_comm]
        exact gap6_10 x y E he h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
    · have hd : D (X 7) (Y 7) (X 9) (Y 9) (X 8) (Y 8) = 4 := by
        change D 6 6 1 9 3 7 = 4
        norm_num [D]
      obtain ⟨p, q, a, b, c, u, v, z⟩ := localBox 7 9 8 (by decide) (by decide) (by decide) hd
      have pos := orientWeighted (goldBox 7).1 (goldBox 9).1 (goldBox 8).1
        (hb 7).2 (hb 9).2 (hb 8).2 a b c u v z hd
        (hm 7 9 8 (by decide) (by decide) (by decide))
      change 0 ≤ (9-7)*x 7 + (7-6)*x 9 + (6-9)*x 8 + (3-1)*y 7 + (6-3)*y 9 + (1-6)*y 8 + D (x 7) (y 7) (x 9) (y 9) (x 8) (y 8) at pos
      have g0 : |x 7 - x 9| ≤ 62/25*(69*E) := by
        exact gap7_9 x y E he h0 h1 h2 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g1 : |x 9 - x 8| ≤ 62/25*(69*E) := by
        rw [abs_sub_comm]
        exact gap8_9 x y E he h0 h1 h2 h3 h4 h6 h7 h8 h9 h11 h13 h15 h17 h19 h20 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have g2 : |x 8 - x 7| ≤ 62/25*(69*E) := by
        rw [abs_sub_comm]
        exact gap7_8 x y E he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h15 h17 h18 h19 h20 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
      have remd := smallX u v z g0 g1 g2
      linarith only [pos, remd]
  have zero : E = 0 := by linarith only [he, improve]
  have bound := cone x y 0 (le_refl _)
    (by linarith only [zero, h0])
    (by linarith only [zero, h1])
    (by linarith only [zero, h2])
    (by linarith only [zero, h3])
    (by linarith only [zero, h4])
    (by linarith only [zero, h5])
    (by linarith only [zero, h6])
    (by linarith only [zero, h7])
    (by linarith only [zero, h8])
    (by linarith only [zero, h9])
    (by linarith only [zero, h10])
    (by linarith only [zero, h11])
    (by linarith only [zero, h12])
    (by linarith only [zero, h13])
    (by linarith only [zero, h14])
    (by linarith only [zero, h15])
    (by linarith only [zero, h16])
    (by linarith only [zero, h17])
    (by linarith only [zero, h18])
    (by linarith only [zero, h19])
    (by linarith only [zero, h20])
    (by linarith only [zero, h21])
    (by linarith only [zero, h22])
    (by linarith only [zero, h23])
    (by linarith only [zero, h24])
    (by linarith only [zero, h25])
    (by linarith only [zero, h26])
    (by linarith only [zero, h27])
    h28 h29 h30 h31 h32 h33 h34 h35
  intro i
  obtain ⟨a,b⟩ := bound i
  rw [mul_zero] at a b
  exact ⟨abs_eq_zero.mp (le_antisymm a (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm b (abs_nonneg _))⟩

#print axioms weighted_exclusion

/-- Unsigned isolation in the closed unit-square sup ball of radius 1/45. -/
theorem unit_square_exclusion (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (competitor : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (near : ∀ i, |a i - X i / 6| ≤ 1/45 ∧ |b i - Y i / 9| ≤ 1/45)
    :
    ∀ i, a i = X i / 6 ∧ b i = Y i / 9 := by
  have hb : InBox (fun i => 6*a i) (fun i => 9*b i) := by
    intro i
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := box i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm : Competitive (fun i => 6*a i) (fun i => 9*b i) := by
    intro i j k hij hik hjk
    rw [scaling]
    linarith only [competitor i j k hij hik hjk]
  have hx (i) : |6*a i - X i| ≤ 2/15 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).1
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hy (i) : |9*b i - Y i| ≤ 1/5 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (near i).2
    exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  let x := fun i => 6*a i - X i
  let y := fun i => 9*b i - Y i
  have ex : (fun i => X i + x i) = fun i => 6*a i := by funext i; dsimp [x]; ring
  have ey : (fun i => Y i + y i) = fun i => 9*b i := by funext i; dsimp [y]; ring
  have h := weighted_exclusion x y (by rw [ex, ey]; exact hb)
    (by rw [ex, ey]; exact hm) (by
      intro i j k _ _ _ _
      refine ⟨0, 0, ?_⟩
      simp only [sub_zero]
      exact ⟨hx i, hx j, hx k, hy i, hy j, hy k⟩)
  intro i
  obtain ⟨h₁, h₂⟩ := h i
  dsimp only [x] at h₁
  dsimp only [y] at h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

#print axioms unit_square_exclusion

/-! A global obstruction. A close pair forces all nine other points
into one half-by-half square, where four quarter boxes hold at most eight. -/

private theorem midpointBound {a b z : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    |z-(a+b)/2| ≤ 1 - |b-a|/2 := by
  rcases ha with ⟨_,_⟩
  rcases hb with ⟨_,_⟩
  rcases hz with ⟨_,_⟩
  rw [abs_le, abs_eq_max_neg, max_def]
  split <;> constructor <;> linarith

private theorem midpointFar {a b c d e f : ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hx : |c-a| ≤ 1/20) (hy : |d-b| ≤ 1/20)
    (hm : 2/27 ≤ |D a b c d e f|) : 1/2 < |e-(a+c)/2| := by
  apply lt_of_not_ge
  intro h
  have t := midpointBound hb hd hf
  have h1 := mul_le_mul hx t (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h (abs_nonneg (d-b))
  rw [show D a b c d e f = (c-a)*(f-(b+d)/2) - (e-(a+c)/2)*(d-b) by unfold D; ring] at hm
  rw [sub_eq_add_neg] at hm
  have u := hm.trans (abs_add_le _ _)
  rw [abs_neg, abs_mul, abs_mul] at u
  linarith only [h1, h2, u, hy]

private theorem commonHalf (m : ℝ) (hm : 0 ≤ m ∧ m ≤ 1) :
    ∃ c : ℝ, ∀ z : ℝ, 0 ≤ z ∧ z ≤ 1 → 1/2 < |z-m| → |z-c| ≤ 1/4 := by
  obtain ⟨hm₁, hm₂⟩ := hm
  by_cases h : m ≤ 1/2
  · refine ⟨3/4, ?_⟩
    rintro z ⟨hl,hu⟩ hz
    rcases lt_abs.mp hz with t | t <;> rw [abs_le] <;> constructor <;> linarith
  · refine ⟨1/4, ?_⟩
    rintro z ⟨hl,hu⟩ hz
    rcases lt_abs.mp hz with t | t <;> rw [abs_le] <;> constructor <;> linarith

private theorem quarterCapacity (a b : Fin 11 → ℝ)
    (hm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (s : Finset (Fin 11)) (c d : ℝ)
    (hs : ∀ i ∈ s, |a i-c| ≤ 1/8 ∧ |b i-d| ≤ 1/8) : s.card ≤ 2 := by
  by_cases h : ∃ i ∈ s, ∃ j ∈ s, i ≠ j
  · obtain ⟨i,hi,j,hj,hij⟩ := h
    have sub : s ⊆ ({i,j} : Finset (Fin 11)) := by
      intro k hk
      by_cases ik : i = k
      · simp [ik]
      by_cases jk : j = k
      · simp [jk]
      have hq := rectangle (hs i hi).1 (hs j hj).1 (hs k hk).1
        (hs i hi).2 (hs j hj).2 (hs k hk).2
      have eq : D (a i-c) (b i-d) (a j-c) (b j-d) (a k-c) (b k-d) =
          D (a i) (b i) (a j) (b j) (a k) (b k) := by unfold D; ring
      rw [eq] at hq
      have u := hm i j k hij ik jk
      unfold area at u
      exfalso
      linarith only [u, hq]
    exact (Finset.card_le_card sub).trans (by simp [hij])
  · have h1 : s.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra hij
      exact h ⟨i,hi,j,hj,hij⟩)
    omega

private theorem splitCapacity (s : Finset (Fin 11)) (a : Fin 11 → ℝ) (c : ℝ)
    (n : ℕ) (hs : ∀ i ∈ s, |a i-c| ≤ 1/4)
    (half : ∀ t : Finset (Fin 11), t ⊆ s → ∀ d : ℝ,
      (∀ i ∈ t, |a i-d| ≤ 1/8) → t.card ≤ n) : s.card ≤ n+n := by
  classical
  let l := s.filter (fun i => a i ≤ c)
  let r := s.filter (fun i => c < a i)
  have hl : l.card ≤ n := by
    apply half l (Finset.filter_subset _ _) (c-1/8)
    intro i hi
    obtain ⟨h,g⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,_⟩ := abs_le.mp (hs i h)
    rw [abs_le]
    constructor <;> linarith
  have hr : r.card ≤ n := by
    apply half r (Finset.filter_subset _ _) (c+1/8)
    intro i hi
    obtain ⟨h,g⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,up⟩ := abs_le.mp (hs i h)
    rw [abs_le]
    constructor <;> linarith
  have sub : s ⊆ l ∪ r := by
    intro i hi
    rcases le_or_gt (a i) c with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le l r).trans (Nat.add_le_add hl hr))

/-- No two points of any competitor fit in a square of side 1/20. -/
theorem unit_square_separation (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (hm : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (i j : Fin 11) (hij : i ≠ j) :
    1/20 < max |a j-a i| |b j-b i| := by
  apply lt_of_not_ge
  intro near
  obtain ⟨hx,hy⟩ := max_le_iff.mp near
  let s := (Finset.univ.erase i).erase j
  have size : s.card = 9 := by
    have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    unfold s
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  obtain ⟨c,hc⟩ := commonHalf ((a i+a j)/2)
    ⟨by linarith [(box i).1.1, (box j).1.1], by linarith [(box i).1.2, (box j).1.2]⟩
  obtain ⟨d,hd⟩ := commonHalf ((b i+b j)/2)
    ⟨by linarith [(box i).2.1, (box j).2.1], by linarith [(box i).2.2, (box j).2.2]⟩
  have confined : ∀ k ∈ s, |a k-c| ≤ 1/4 ∧ |b k-d| ≤ 1/4 := by
    intro k hk
    obtain ⟨kj,hk'⟩ := Finset.mem_erase.mp hk
    have ki := (Finset.mem_erase.mp hk').1
    have u := hm i j k hij ki.symm kj.symm
    unfold area at u
    have g : 2/27 ≤ |D (a i) (b i) (a j) (b j) (a k) (b k)| := by linarith only [u]
    have f : 2/27 ≤ |D (b i) (a i) (b j) (a j) (b k) (a k)| := by
      rw [show D (b i) (a i) (b j) (a j) (b k) (a k) =
        -D (a i) (b i) (a j) (b j) (a k) (b k) by unfold D; ring, abs_neg]
      exact g
    exact ⟨hc _ (box k).1 (midpointFar (box i).2 (box j).2 (box k).2 hx hy g),
      hd _ (box k).2 (midpointFar (box i).1 (box j).1 (box k).1 hy hx f)⟩
  have cap : s.card ≤ 4+4 := by
    apply splitCapacity s a c 4 (fun k hk => (confined k hk).1)
    intro t ht p hp
    apply splitCapacity t b d 2 (fun k hk => (confined k (ht hk)).2)
    intro v hv q hq
    exact quarterCapacity a b hm v p q (fun k hk => ⟨hp k (hv hk), hq k hk⟩)
  omega

#print axioms unit_square_separation
end ProofAtlas500.Heilbronn
