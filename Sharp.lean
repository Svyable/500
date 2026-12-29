module
public import Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Phase
open Real
noncomputable section
set_option maxHeartbeats 800000

variable {r x y : ℝ}

def angle (r x : ℝ) := arctan (x / r)

lemma difference (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    angle r y - angle r x = arctan (r * (y-x) / (r^2+x*y)) := by
  have h : y/r * (-(x/r)) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by positivity))) zero_lt_one
  unfold angle
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add h]
  congr 1
  have u : 0 < 1 - y/r * (-(x/r)) := by linarith
  have v : 0 < r^2+x*y := by positivity
  apply (div_eq_div_iff u.ne' v.ne').mpr
  field_simp
  ring

lemma smallAngle (hr : 0 < r) : r ≤ arctan r * (1+r^2) := by
  have a := Real.sin_le (arctan_nonneg.mpr hr.le)
  rw [sin_arctan] at a
  apply (div_le_iff₀ (by positivity : 0 < 1+r^2)).mp
  apply le_trans _ a
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+r^2), sq_nonneg (√(1+r^2)-1)]

lemma complement (hr : 0 < r) (hx : 0 < x) :
    π/2 - angle r x = arctan (r/x) := by
  unfold angle
  rw [← arctan_inv_of_pos (by positivity : 0 < x/r), inv_div]

def deficit (P : Arm) (i : ℕ) :=
  1 - (if i = 0 then 1 else P.b (i-1))

lemma progress {P : Arm} {m : ℕ} (hr : 0 < r) (h : Rigid P (r^2) m)
    (i : ℕ) (hi : i ≤ m) :
    0 ≤ deficit P i ∧ (i:ℝ) * arctan r ≤ angle r (deficit P i) := by
  induction i with
  | zero => simp [deficit,angle]
  | succ i ih =>
    obtain ⟨hx,ha⟩ := ih (by omega)
    let x := deficit P i
    let y := deficit P (i+1)
    have by' : P.b i = 1-y := by simp [y,deficit]
    have u : 1+x+r^2 < P.a i := by
      unfold x deficit
      linarith [h i (by omega)]
    have a := P.unit i
    rw [by'] at a
    have e : x + r^2 < y := by
      nlinarith only [a,u,sq_nonneg (P.a i - 1),sq_nonneg y]
    have hy : 0 ≤ y := by change 0 ≤ x at hx; nlinarith
    have z : r^2+x*y < y-x := by
      change 0 ≤ x at hx
      nlinarith only [a,u,sq_nonneg (P.a i - 1 - y),
        mul_nonneg hy (show 0 ≤ P.a i - 1 - x by nlinarith)]
    have b : arctan r ≤ angle r y - angle r x := by
      rw [difference hr hx hy]
      apply arctan_mono
      apply (le_div_iff₀ (by change 0 ≤ x at hx; positivity : 0 < r^2+x*y)).mpr
      exact mul_le_mul_of_nonneg_left z.le hr.le
    refine ⟨hy,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    change (i:ℝ) * arctan r ≤ angle r x at ha
    change _ ≤ angle r y
    linarith only [ha,b]

theorem angularUpper (hr : 0 < r) (hs : r ≤ 1/16) {m : ℕ} (h : Hard (r^2) m) :
    (m:ℝ)*r < π/2 := by
  obtain ⟨P,k⟩ := necessity (sq_nonneg r) h
  have b := (progress hr k m le_rfl).2
  have q : deficit P m ≤ 1 := by
    unfold deficit
    split
    · norm_num
    · linarith [(P.pos (m-1)).2]
  have c : angle r (deficit P m) ≤ angle r 1 :=
    arctan_mono (div_le_div_of_nonneg_right q hr.le)
  have t := complement hr (show (0:ℝ) < 1 by norm_num)
  rw [div_one] at t
  have a : ((m:ℝ)+1)*arctan r ≤ π/2 := by linarith only [b,c,t]
  have z : π/2*r < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hr.le]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1+r^2),
    mul_le_mul_of_nonneg_left (smallAngle hr) (by positivity : 0 ≤ (m:ℝ)+1),
    mul_lt_mul_of_pos_right z hr]

def incoming (r x : ℝ) := 1+x+(r^2+r^4)
def nextDef (r x : ℝ) := 1 - √(2 - incoming r x ^ 2)

lemma disk (hr : 0 < r) (hs : r ≤ 1/16) (hx : 0 ≤ x) (h : x ≤ 1/5) :
    0 ≤ incoming r x ∧ incoming r x ^ 2 + (1-nextDef r x)^2 = 2 ∧
    x ≤ nextDef r x ∧ nextDef r x ≤ 1/3 := by
  have w : r^2 ≤ 1/256 := by nlinarith
  have v : r^4 ≤ 1/256 := by
    linarith only [mul_self_le_mul_self (sq_nonneg r) w]
  have a : 0 ≤ incoming r x := by unfold incoming; positivity
  have b : incoming r x ≤ 61/50 := by unfold incoming; linarith
  have c : 4/9 ≤ 2 - incoming r x ^ 2 := by nlinarith
  have e := Real.sq_sqrt (show 0 ≤ 2 - incoming r x ^ 2 by linarith)
  have f : incoming r x ^ 2 + (1-nextDef r x)^2 = 2 := by
    unfold nextDef
    linarith
  refine ⟨a,f,?_,?_⟩
  · have u : 1+x ≤ incoming r x := by unfold incoming; nlinarith [sq_nonneg (r^2)]
    nlinarith only [u,f,sq_nonneg (incoming r x - 1),sq_nonneg (nextDef r x)]
  · unfold nextDef
    nlinarith [Real.sqrt_nonneg (2 - incoming r x ^ 2)]

lemma stepBound (hr : 0 < r) (hs : r ≤ 1/16) (hx : 0 ≤ x) (xy : x ≤ y)
    (hy : y ≤ 1/3) (unit : incoming r x ^ 2 + (1-y)^2 = 2) :
    angle r y - angle r x ≤ r * (1+2*r+(y-x)) := by
  let L := r^2+x*y
  let s := r^2+r^4
  let z := y-x
  have hz : 0 ≤ z := sub_nonneg.mpr xy
  have zu : z ≤ 1/3 := by unfold z; linarith
  have yp := hx.trans xy
  have lp : 0 < L := by unfold L; positivity
  have ls : r^2 ≤ L := by unfold L; nlinarith
  have rx : 2*r*x ≤ L := by unfold L; nlinarith [sq_nonneg (r-x)]
  have sl : 0 ≤ s := by unfold s; positivity
  have su : s ≤ 2*r^2 := by
    unfold s
    nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1-r^2 by nlinarith)]
  have sx : s*x ≤ r*L := by
    linarith only [mul_le_mul_of_nonneg_right su hx,mul_le_mul_of_nonneg_left rx hr.le]
  have sr : r^4 + s^2/2 ≤ r*L := by
    have q : 3*r^2 ≤ r := by nlinarith
    nlinarith only [mul_self_le_mul_self sl su, mul_le_mul_of_nonneg_right q (sq_nonneg r),
      mul_le_mul_of_nonneg_left ls hr.le]
  have main : z ≤ (1+2*r)*L + z^2/2 := by
    have eq : z = L + z^2/2 + r^4 + s*x + s^2/2 := by
      unfold z L s
      unfold incoming at unit
      linarith only [unit]
    linarith only [eq,sx,sr]
  have twice : z ≤ 2*L := by nlinarith [mul_le_mul_of_nonneg_right hs lp.le]
  have cap : z ≤ (1+2*r+z)*L := by nlinarith only [main,mul_le_mul_of_nonneg_left twice hz]
  rw [difference hr hx yp]
  apply le_trans (arctan_le_self (div_nonneg (mul_nonneg hr.le hz) lp.le))
  apply (div_le_iff₀ lp).mpr
  exact (mul_le_mul_of_nonneg_left cap hr.le).trans_eq (mul_assoc _ _ _).symm

def track (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => nextDef r (track r i)

lemma trackSmall (hr : 0 < r) (hy : x ≤ 1/3)
    {i : ℕ} (hi : (i:ℝ)*r + 10*r ≤ π/2)
    (ha : angle r x ≤ (i:ℝ)*r*(1+2*r) + r*x) : x ≤ 1/5 := by
  by_contra! h
  have a := complement hr (by linarith : 0 < x)
  have xp : 0 < x := by linarith
  have t := Real.arctan_le_self (by positivity : 0 ≤ r/x)
  have k : r/x ≤ 5*r := (div_le_iff₀ (by linarith : 0 < x)).mpr (by nlinarith)
  have u : (i:ℝ)*r ≤ 2 := by linarith [Real.pi_le_four]
  linarith only [a,t,k,ha,hi,hr,mul_le_mul_of_nonneg_left u hr.le,
    mul_le_mul_of_nonneg_left hy hr.le]

lemma trackBound (hr : 0 < r) (hs : r ≤ 1/16) (i : ℕ)
    (hi : (i:ℝ)*r + 10*r ≤ π/2) :
    0 ≤ track r i ∧ track r i ≤ 1/5 ∧
      angle r (track r i) ≤ (i:ℝ)*r*(1+2*r) + r*track r i := by
  induction i with
  | zero => norm_num [track,angle]
  | succ i ih =>
    rw [Nat.cast_succ] at hi
    obtain ⟨p,q,u⟩ := ih (by linarith)
    obtain ⟨_,e,f,g⟩ := disk hr hs p q
    have h := stepBound hr hs p f g e
    rw [track]
    have a : angle r (nextDef r (track r i)) ≤
        ((i:ℝ)+1)*r*(1+2*r) + r*nextDef r (track r i) := by linarith only [h,u]
    refine ⟨p.trans f,?_,by rw [Nat.cast_succ]; exact a⟩
    apply trackSmall (i := i+1) hr g
    · rw [Nat.cast_succ]; exact hi
    · rw [Nat.cast_succ]; exact a

theorem angularLower (hr : 0 < r) (hs : r ≤ 1/16) {m : ℕ}
    (hm : (m:ℝ)*r + 10*r ≤ π/2) : Hard (r^2) m := by
  have ok (i : ℕ) (hi : i < m) := trackBound hr hs i (by
    have h : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    linarith [mul_le_mul_of_nonneg_right h hr.le])
  let P : Arm := {
    n := m
    a := fun i => if i < m then incoming r (track r i) else 0
    b := fun i => if i < m then 1-track r (i+1) else 0
    pos := by
      intro i
      split
      · rename_i hi
        obtain ⟨p,q,_⟩ := ok i hi
        obtain ⟨a,_,_,b⟩ := disk hr hs p q
        rw [track]
        exact ⟨a,by linarith⟩
      · simp
    unit := by
      intro i
      split
      · rename_i hi
        obtain ⟨p,q,_⟩ := ok i hi
        rw [track]
        exact (disk hr hs p q).2.1.le
      · norm_num
    pad := by intro i hi; simp [Nat.not_lt.mpr hi] }
  apply sufficiency (P := P) (sq_nonneg r)
  intro i hi
  change i < m at hi
  have h : (0:ℝ) < r^4 := by positivity
  cases i with
  | zero =>
    simp only [P,ite_true,ite_eq_left hi,track,incoming]
    linarith
  | succ i =>
    simp only [P,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left hi,
      ite_eq_left (show i < m by omega),incoming]
    linarith

lemma greatestHard (hr : 0 < r) (hs : r ≤ 1/16) :
    ∃ n : ℕ, Hard (r^2) n ∧ ∀ m : ℕ, Hard (r^2) m → m ≤ n := by
  classical
  have z : Hard (r^2) 0 := by
    apply (exactCriterion (sq_nonneg r)).mpr
    exact ⟨trim (Classical.choose (necessity le_rfl (critical 0))) 0,rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (π/2/r)
  have ex : ∃ n : ℕ, ¬ Hard (r^2) n := by
    refine ⟨k,fun h => ?_⟩
    exact (angularUpper hr hs h).asymm ((div_lt_iff₀ hr).mp hk)
  have bad := Nat.find_spec ex
  have pos : 0 < Nat.find ex := Nat.pos_of_ne_zero (fun e => bad (e.symm ▸ z))
  refine ⟨Nat.find ex - 1,not_not.mp (Nat.find_min ex (by omega : Nat.find ex - 1 < Nat.find ex)),?_⟩
  intro m h
  by_contra! b
  apply bad
  obtain ⟨P,Q,s,t,w,v,pol,a,c,e,f,g,j,u⟩ := h
  exact ⟨P,Q,s,t,w,v,pol,a,c,e,f,g,j,fun p q h' =>
    le_trans (by omega : Nat.find ex ≤ m) (u p q h')⟩

/-- The maximum unavoidable number of edits in the two-arm insertion problem,
with additive error less than eleven. Coefficients in Hard are scaled by √2. -/
theorem sharpPi (ε : ℝ) (hε : 0 < ε) (small : ε ≤ 1/512) :
    ∃ n : ℕ, Hard (√2 * ε) n ∧
      (∀ m : ℕ, Hard (√2 * ε) m → m ≤ n) ∧
      π / (2 * √(√2) * √ε) - 11 < (n:ℝ) ∧
      (n:ℝ) < π / (2 * √(√2) * √ε) := by
  let r := √(√2) * √ε
  have hr : 0 < r := by unfold r; positivity
  have e : r^2 = √2 * ε := by
    unfold r
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hε.le]
  have hs : r ≤ 1/16 := by
    have sq : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_le_mul_of_nonneg_right sq hε.le]
  obtain ⟨n,f,g⟩ := greatestHard hr hs
  have a := angularUpper hr hs f
  have b : π/2 < ((n+1:ℕ):ℝ)*r + 10*r := by
    by_contra! h
    have k := g (n+1) (angularLower hr hs h)
    omega
  rw [Nat.cast_succ] at b
  rw [← e,mul_assoc (2:ℝ) (√(√2)) (√ε)]
  change ∃ n : ℕ, Hard (r^2) n ∧ (∀ m : ℕ, Hard (r^2) m → m ≤ n) ∧
    π / (2*r) - 11 < (n:ℝ) ∧ (n:ℝ) < π / (2*r)
  refine ⟨n,f,g,?_,?_⟩
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ (show 0 < 2*r by positivity)).mpr
    linarith only [b]
  · apply (lt_div_iff₀ (show 0 < 2*r by positivity)).mpr
    linarith only [a]

end
end Phase

#print axioms Phase.sharpPi
