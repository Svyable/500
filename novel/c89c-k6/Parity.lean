import Weighted

namespace Both
open Finset UPhase
noncomputable section
set_option maxHeartbeats 2000000

-- Complement notation makes the constants in the comparison cancel.
def mass (f : Mat) := ∑ i, ∑ j, (1 - f i j ^ 4)
def col (f : Mat) := ∑ i, ∑ j, ∑ k, (1 - (f i k*f j k)^2)
def rows (f : Mat) := ∑ i, ∑ k, ∑ l, (1 - (f i k*f i l)^2)
def invoice (f : Mat) :=
  29*total f f f f + 90*aligned f f f f + 90*(rows f+col f) + 192*mass f

private theorem pair (a b : U → ℝ) (p : Equiv.Perm U) :
    4*UPhase.diag a b p ≤ cut a b - 2*∑ i, ((1-a i^2)+(1-b i^2)) := by
  have t := Joint.bilinear a b p
  unfold UPhase.diag
  rw [cut_eq]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,U,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at t ⊢
  linarith only [t]

private theorem match4 (f g h l : Mat) :
    4*aligned f g h l ≤ total f g h l -
      2*∑ i, ∑ j, ∑ k, ((1-(f i k*g j k)^2)+(1-(h i k*l j k)^2)) := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    pair (row f g i j) (row h l i j) (shift i j)
  simp only [sum_sub_distrib,← mul_sum] at t
  unfold aligned total
  exact t

private theorem two (x y : ℝ) :
    (1-x^4)+(1-y^4) ≤ 2*(1-(x*y)^2) := by
  linarith only [sq_nonneg (x^2-y^2)]

theorem signed_red (f g h l : Mat) :
    4*(total f g h l - aligned f g h l) ≥
      3*total f g h l + 8*(mass f+mass g+mass h+mass l) := by
  have step (x y z w : ℝ) :
      ((1-x^4)+(1-y^4))+((1-z^4)+(1-w^4)) ≤
      2*((1-(x*y)^2)+(1-(z*w)^2)) := by linarith only [two x y,two z w]
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => step (f i k) (g j k) (h i k) (l j k)
  have u := match4 f g h l
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at t u
  unfold mass
  linarith only [t,u]

private theorem row_bound (f : Mat) : 8*rows f ≤ total f f f f := by
  have point (x y z w : ℝ) :
      (1-(x*z)^2)+(1-(y*w)^2) ≤ 2*(1-x*y*(z*w)) := by
    linarith only [sq_nonneg (x*z-y*w)]
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun m _ =>
      point (f i k) (f j k) (f i m) (f j m)
  unfold rows total cut row
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at t
  linarith only [t]

theorem signed_blue (f : Mat) :
    invoice f ≤ 251/4*total f f f f + 192*mass f := by
  have h := match4 f f f f
  simp only [sum_add_distrib] at h
  have t := row_bound f
  unfold invoice col
  linarith only [h,t]

private theorem floor_rows (f : Mat) : 8*mass f ≤ rows f := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun k _ =>
    sum_le_sum (s := univ) fun l _ => two (f i k) (f i l)
  unfold mass rows
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at t
  linarith only [t]

theorem floor_total (f : Mat) : 64*mass f ≤ total f f f f := by
  linarith only [floor_rows f,row_bound f]

theorem floor_blue (f : Mat) : 4208*mass f ≤ invoice f := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => two (f i k) (f j k)
  have hc : 8*mass f ≤ col f := by
    unfold mass col
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,U,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat] at t
    linarith only [t]
  have a (v : U → ℝ) (p : Equiv.Perm U) :
      (∑ i, (1-v i^2)) ≤ UPhase.diag v v p := by
    have t' := sum_le_sum (s := univ) fun i _ =>
      (show (1-v i^2)+(1-v (p i)^2) ≤ 2*(1-v i*v (p i)) by
        linarith only [sq_nonneg (v i-v (p i))])
    rw [sum_add_distrib,Equiv.sum_comp p (fun i => 1-v i^2),← mul_sum] at t'
    unfold UPhase.diag
    linarith only [t']
  have ha : col f ≤ aligned f f f f :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => a (row f f i j) (shift i j)
  unfold invoice
  linarith only [ha,hc,floor_total f,floor_rows f]

def cost (s x : ℝ) := (1-x^4)+302/64*(x-s)^2
def dev (s : ℝ) (f : Mat) := ∑ i, ∑ j, (f i j-s)^2

private theorem omit_pair (a b : U → ℝ) (F : U → U → ℝ)
    (p : Equiv.Perm U) (h : ∀ i j, 4*F i j ≤ a i+b j) :
    4*((∑ i, ∑ j, F i j) - ∑ i, F i (p i)) ≤ 7*((∑ i, a i)+∑ j, b j) := by
  have sub (i : U) :
      4*((∑ j, F i j) - F i (p i)) ≤ (∑ j, (a i+b j)) - (a i+b (p i)) := by
    have t := sum_le_sum (s := univ.erase (p i)) fun j _ => h i j
    rw [← mul_sum, sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _)] at t
    exact t
  have t := sum_le_sum (s := univ) fun i _ => sub i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,Equiv.sum_comp p b,
    sum_const,card_univ,U,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  linarith only [t]

structure Cell where
  x : Mat
  y : Mat
  unit : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1
  cap : ∀ i j, (y i j)^2 ≤ (x i j)^2

theorem clip_red (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (f g h l : Cell) :
    4*red f.x g.x h.x l.x ≤ 56*(mass f.x+mass g.x+mass h.x+mass l.x) +
      56*(302/64)*(dev s f.x+dev s g.x+dev s h.x+dev s l.x) := by
  have point (x y z w : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
      (hz : 0 ≤ z ∧ z ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
      4*(1-x*y*(z*w)) ≤ (cost s x+cost s y)+(cost s z+cost s w) := by
    have t := EdgeMeans.quartic s x y z w hs cap hx hy hz hw
    unfold EdgeMeans.rem4 at t
    unfold cost
    linarith only [t,EdgeMeans.fourth_upper s x hs cap hx,EdgeMeans.fourth_upper s y hs cap hy,
      EdgeMeans.fourth_upper s z hs cap hz,EdgeMeans.fourth_upper s w hs cap hw,
      sq_nonneg (x-s),sq_nonneg (y-s),sq_nonneg (z-s),sq_nonneg (w-s)]
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    omit_pair (fun k => cost s (f.x i k)+cost s (g.x j k))
      (fun m => cost s (h.x i m)+cost s (l.x j m))
      (fun k m => 1 - row f.x g.x i j k*row h.x l.x i j m)
      (shift i j) (fun k m => point _ _ _ _ (f.unit i k) (g.unit j k) (h.unit i m) (l.unit j m))
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,cost,sum_const,card_univ,U,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at t
  unfold red total cut aligned UPhase.diag mass dev
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,U,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [t]

def charge (f : Cell) := invoice f.y - invoice f.x

private theorem bound (f : Cell) :
    charge f ≤ 63*total f.y f.y f.y f.y + 672*mass f.y - 4704*mass f.x := by
  have r : mass f.x ≤ mass f.y := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have t := f.cap i j
    linarith only [mul_nonneg (sub_nonneg.mpr t)
      (add_nonneg (sq_nonneg (f.x i j)) (sq_nonneg (f.y i j)))]
  unfold charge
  linarith only [r,signed_blue f.y,floor_blue f.x,floor_total f.y]

theorem parity_face (s : ℝ) (hs : 0 ≤ s) (cap : s ≤ 57/100) (f g h l : Cell) :
    45/12*(charge f+charge g+charge h+charge l -
      336*(red f.y g.y h.y l.y-red f.x g.x h.x l.x)) ≤
      83250*(dev s f.x+dev s g.x+dev s h.x+dev s l.x) := by
  have b := signed_red f.y g.y h.y l.y
  have d (a : Mat) : 0 ≤ dev s a :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have r := clip_red s hs cap f g h l
  unfold red at *
  linarith only [r,b,bound f,bound g,bound h,bound l,reflection f.y g.y h.y l.y,
    d f.x,d g.x,d h.x,d l.x]

#print axioms parity_face
end
end Both
