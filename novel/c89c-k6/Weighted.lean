import EdgeMeans

namespace Joint
open UPhase Finset
noncomputable section
set_option maxHeartbeats 1800000

structure Side where
  x : Mat
  y : Mat
  unit : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1
  sign : ∀ i j, (y i j)^2 = (x i j)^2

def dev (s : ℝ) (f : Side) := ∑ i, ∑ j, (f.x i j - s)^2
def mass (f : Side) := ∑ i, ∑ j, (1 - (f.x i j)^4)
def T (f g h l : Side) := total f.y g.y h.y l.y - total f.x g.x h.x l.x
def A (f g h l : Side) := aligned f.y g.y h.y l.y - aligned f.x g.x h.x l.x
def bill (f : Side) := 29*T f f f f + 90*A f f f f

private theorem bilinear (a b : U → ℝ) (p : Equiv.Perm U) :
    (∑ i, a i)*(∑ i, b i) - 4*∑ i, a i*b (p i) ≤ 2*∑ i, ((a i)^2+(b i)^2) := by
  let u := ∑ i, a i
  let v := ∑ i, b i
  have h := sum_nonneg (s := univ) fun i _ => sq_nonneg (8*(a i+b (p i))-(u+v))
  simp only [sub_sq, mul_pow, add_sq (a _) _,mul_assoc (2:ℝ) (a _) _, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul, Equiv.sum_comp p b, Equiv.sum_comp p (fun i => (b i)^2)] at h
  rw [sum_const,card_univ] at h
  norm_num only [U,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [sum_add_distrib]
  unfold u v at *
  linarith only [h,sq_nonneg ((∑ i, a i)-(∑ i, b i))]

theorem weighted_matching (a b u v : U → ℝ) (p : Equiv.Perm U) (c : ℝ)
    (ha : ∀ i, (u i)^2 = (a i)^2) (hb : ∀ i, (v i)^2 = (b i)^2) :
    4*(diag u v p - diag a b p) - (cut u v - cut a b) ≤
      4*∑ i, ((a i-c)^2+(b i-c)^2) := by
  have h := bilinear u v p
  simp only [ha,hb] at h
  have k := bilinear (fun i => a i-c) (fun i => c-b i) p
  simp only [sub_sq,sub_mul,mul_sub,mul_assoc (2:ℝ) _ _,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← sum_mul,Equiv.sum_comp p b] at k ⊢
  unfold UPhase.diag
  rw [cut_eq,cut_eq,sum_sub_distrib,sum_sub_distrib]
  norm_num only [sum_const,card_univ,U,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at k ⊢
  rw [sum_add_distrib] at h
  linarith only [h,k]

private theorem prod_cost (s x y : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100)
    (hx : 0 ≤ x ∧ x ≤ 1) :
    (x*y-s^2)^2 ≤ 133/100*((x-s)^2+(y-s)^2) := by
  have q : 0 ≤ 133/100 - x^2 - s^2 := by nlinarith [hx.1,hx.2]
  linarith only [sq_nonneg (x*(x-s)-s*(y-s)),mul_nonneg q
    (show 0 ≤ (x-s)^2+(y-s)^2 by positivity)]

theorem weighted_thin (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (f g h l : Side) :
    4*A f g h l - T f g h l ≤ 4*8*(133/100)*(dev s f+dev s g+dev s h+dev s l) := by
  have point (i j : U) :
      4*(diag (row f.y g.y i j) (row h.y l.y i j) (shift i j) -
        diag (row f.x g.x i j) (row h.x l.x i j) (shift i j)) -
      (cut (row f.y g.y i j) (row h.y l.y i j) - cut (row f.x g.x i j) (row h.x l.x i j)) ≤
      4*∑ k, 133/100*(((f.x i k-s)^2+(g.x j k-s)^2)+((h.x i k-s)^2+(l.x j k-s)^2)) := by
    refine (weighted_matching _ _ _ _ _ (s^2) (fun k => ?_) (fun k => ?_)).trans ?_
    · rw [row,row,mul_pow,mul_pow,f.sign,g.sign]
    · rw [row,row,mul_pow,mul_pow,h.sign,l.sign]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun k _ => ?_
    rw [mul_add]
    exact add_le_add (prod_cost s _ _ hs cap (f.unit i k)) (prod_cost s _ _ hs cap (h.unit i k))
  have r := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => point i j
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,U,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at r
  unfold T A aligned total dev
  linarith only [r]

private theorem self (f : Side) :
    64*mass f ≤ total f.x f.x f.x f.x := by
  have point (x y z w : ℝ) :
      (1-x^4)+(1-y^4)+(1-z^4)+(1-w^4) ≤ 4*(1-x*y*(z*w)) := by
    linarith only [sq_nonneg (x^2-y^2),sq_nonneg (z^2-w^2),sq_nonneg (x*y-z*w)]
  have r := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun m _ =>
      point (f.x i k) (f.x j k) (f.x i m) (f.x j m)
  unfold mass total cut row
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at r
  linarith only [r]

private theorem spread (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (f g h l : Side) :
    4*total f.x g.x h.x l.x ≤ 64*(mass f+mass g+mass h+mass l) +
      302*(dev s f+dev s g+dev s h+dev s l) := by
  have point (x y z w : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
      (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
      4*(1-x*y*(z*w)) ≤ ((1-x^4)+(1-y^4)+(1-z^4)+(1-w^4)) +
        302/64*((x-s)^2+(y-s)^2+(z-s)^2+(w-s)^2) := by
    have t := EdgeMeans.quartic s x y z w hs cap hx hy hz hw
    unfold EdgeMeans.rem4 at t
    linarith only [t,EdgeMeans.fourth_upper s x hs cap hx,EdgeMeans.fourth_upper s y hs cap hy,
      EdgeMeans.fourth_upper s z hs cap hz,EdgeMeans.fourth_upper s w hs cap hw,
      sq_nonneg (x-s),sq_nonneg (y-s),sq_nonneg (z-s),sq_nonneg (w-s)]
  have r := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun m _ =>
      point _ _ _ _ (f.unit i k) (g.unit j k) (h.unit i m) (l.unit j m)
  unfold mass total cut row dev
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at r
  linarith only [r]

private theorem positive (f g h l : Side) : 0 ≤ T f g h l := by
  unfold T total cut row
  apply sub_nonneg.mpr
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => sum_le_sum fun m _ => ?_
  have p := mul_nonneg (mul_nonneg (f.unit i k).1 (g.unit j k).1)
    (mul_nonneg (h.unit i m).1 (l.unit j m).1)
  have e : (f.y i k*g.y j k*(h.y i m*l.y j m))^2 = (f.x i k*g.x j k*(h.x i m*l.x j m))^2 := by
    simp only [mul_pow,f.sign,g.sign,h.sign,l.sign]
  exact sub_le_sub_left (le_of_sq_le_sq e.le p) _

/-- Arbitrary probability and sign at each of 256 incidences on a square. -/
theorem weighted_face (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (f g h l : Side) :
    bill f + bill g + bill h + bill l ≤ 336*(T f g h l-A f g h l) +
      23000*(dev s f+dev s g+dev s h+dev s l) := by
  have r : T f f f f + T g g g g + T h h h h + T l l l l ≤ 4*T f g h l +
      302*(dev s f+dev s g+dev s h+dev s l) := by
    unfold T
    linarith only [spread s hs cap f g h l,self f,self g,self h,self l,
      reflection f.y g.y h.y l.y]
  have d (a : Side) : 0 ≤ dev s a :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have e := weighted_thin s hs cap
  unfold bill
  linarith only [r,e f g h l,e f f f f,e g g g g,e h h h h,e l l l l,
    positive f g h l,d f,d g,d h,d l]

#print axioms weighted_matching
#print axioms weighted_face
end
end Joint
