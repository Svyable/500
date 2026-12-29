module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp

/-!
# Sharp leading coefficient for one update on weighted paths

The comparison target is Phase.sharpPi at the end. Its complete statement is
reproduced here for inspection. All definitions it uses follow immediately.
The rest of this file carries the proof so the reference has no holes.
The separate solution is built from Phase and Sharp. See README for the
normalization, the proof in ordinary mathematics and the prior work.

theorem sharpPi (ε : ℝ) (hε : 0 < ε) (small : ε ≤ 1/512) :
    ∃ n : ℕ, Hard (√2 * ε) n ∧
      (∀ m : ℕ, Hard (√2 * ε) m → m ≤ n) ∧
      π / (2 * √(√2) * √ε) - 11 < (n:ℝ) ∧
      (n:ℝ) < π / (2 * √(√2) * √ε)
-/

@[expose] public section

namespace Phase
open Finset
noncomputable section

/-- Finite path from the proposed bridge outwards. Endpoint magnitudes a and b are zero after n. The scaled Euclidean norm is at most √2. -/
structure Arm where
  n : ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  pos : ∀ i, 0 ≤ a i ∧ 0 ≤ b i
  unit : ∀ i, a i ^ 2 + b i ^ 2 ≤ 2
  pad : ∀ i, n ≤ i → a i = 0 ∧ b i = 0

/-- Boolean column signs. Values outside the arm do not matter. -/
abbrev Signs := ℕ → Bool
/-- Signed contribution. True means positive. -/
def val (s : Bool) (a : ℝ) := if s then a else -a
/-- All interior row budgets before insertion, including the padded terminal row. The initial endpoint is automatically safe by the column bound. -/
def Good (P : Arm) (d : ℝ) (s : Signs) :=
  ∀ i, |val (s i) (P.b i) + val (s (i+1)) (P.a (i+1))| ≤ 2+d

/-- Interior feasibility and the new row budget at the bridge endpoint. -/
def Fits (P : Arm) (d w : ℝ) (s : Signs) (u : Bool) :=
  Good P d s ∧ |val (s 0) (P.a 0) + val u w| ≤ 2+d

/-- Hamming distance on the n old signs of one arm. -/
def cost (P : Arm) (s t : Signs) :=
  ∑ i ∈ range P.n, if s i = t i then 0 else (1:ℕ)

/-- There is a bridge sign meeting both endpoint budgets. The polarity records equal or opposite bridge entries. -/
def Joined (P Q : Arm) (d w v : ℝ) (pol : Bool) (s t : Signs) :=
  ∃ u, Fits P d w s u ∧ Fits Q d v t (if pol then u else !u)

/-- Some two arms and feasible initial signs require at least m old sign edits after one feasible insertion. The lighter bridge endpoint is listed first. -/
def Hard (d : ℝ) (m : ℕ) :=
  ∃ (P Q : Arm) (s t : Signs) (w v : ℝ) (pol : Bool),
    0 ≤ w ∧ w ≤ v ∧ w^2+v^2 ≤ 2 ∧ Good P d s ∧ Good Q d t ∧
    (∃ p q, Joined P Q d w v pol p q) ∧
    ∀ p q, Joined P Q d w v pol p q → m ≤ cost P s p + cost Q t q

def Rigid (P : Arm) (d : ℝ) (m : ℕ) :=
  ∀ i < m, 2+d < (if i = 0 then 1 else P.b (i-1)) + P.a i

variable {P : Arm} {d : ℝ} {m : ℕ}

lemma bounds (P : Arm) (i : ℕ) : P.a i ≤ 2 ∧ P.b i ≤ 2 := by
  constructor <;> nlinarith [P.unit i, sq_nonneg (P.a i - 1), sq_nonneg (P.b i - 1),
    sq_nonneg (P.a i), sq_nonneg (P.b i)]

lemma price {a b x : ℝ} (h : a^2+b^2 ≤ 2) :
    x^2*(a-1)+(x-1)^2*(b-1) ≤ 2 := by
  have u : 0 ≤ x^2*(2-a^2-b^2) := mul_nonneg (sq_nonneg _) (by linarith)
  have v : 0 ≤ (x-1)^2*(2-a^2-b^2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [u,v,sq_nonneg (x*(a-1)-1),sq_nonneg ((x-1)*(b-1)+1),
    sq_nonneg (x*(b-1)+1),sq_nonneg ((x-1)*(a-1)-1)]

lemma telescope (P : Arm) (hd : 0 ≤ d) (k i : ℕ)
    (h : ∀ j, i ≤ j → j < i+k → 2+d < (if j = 0 then 1 else P.b (j-1)) + P.a j) :
    d*(k:ℝ)^3 ≤ 6*k + 3*(k:ℝ)^2*((if i = 0 then 1 else P.b (i-1))-1) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have q := ih (i+1) (by intro j a b; apply h <;> omega)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at q
    have p := price (x := (k:ℝ)+1) (P.unit i)
    rw [add_sub_cancel_right] at p
    have u := mul_le_mul_of_nonneg_left (h i le_rfl (by omega)).le (sq_nonneg ((k:ℝ)+1))
    push_cast
    linarith only [q,p,u,mul_nonneg hd (show 0 ≤ 3*(k:ℝ)+2 by positivity)]

theorem ceiling (hd : 0 ≤ d) (hm : 0 < m) (h : Rigid P d m) :
    d*(m:ℝ)^2 ≤ 6 := by
  have z := telescope P hd m 0 (by simpa [Rigid] using h)
  simp only [ite_true, sub_self, mul_zero, add_zero] at z
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by exact_mod_cast hm)
  linarith

def ramp (m : ℕ) (t : ℝ) (ht : 0 < t) (small : 32*t*(m:ℝ)^2 ≤ 1) : Arm where
  n := m
  a i := if i < m then 1+4*((i:ℝ)+1)*t else 0
  b i := if i < m then 1-(4*((i:ℝ)+1)+2)*t else 0
  pos i := by
    split
    · rename_i hi
      have a : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
      have b : (0:ℝ) ≤ i := by positivity
      constructor
      · positivity
      · nlinarith [mul_le_mul_of_nonneg_right (show 4*((i:ℝ)+1)+2 ≤ 32*(m:ℝ)^2 by
          nlinarith [sq_nonneg ((m:ℝ)-1)]) ht.le]
    · simp
  unit i := by
    split
    · rename_i hi
      have a : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
      have b : (0:ℝ) ≤ i := by positivity
      have L : (4*((i:ℝ)+1))^2+(4*((i:ℝ)+1)+2)^2 ≤ 128*(m:ℝ)^2 := by
        nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ (i:ℝ)+1) a]
      linarith only [mul_le_mul_of_nonneg_right L (sq_nonneg t),
        mul_le_mul_of_nonneg_right small ht.le]
    · norm_num
  pad i hi := by simp [Nat.not_lt.mpr hi]

theorem rampRigid (ht : 0 < d) (small : 32*d*(m:ℝ)^2 ≤ 1) :
    Rigid (ramp m d ht small) d m := by
  intro i h
  cases i with
  | zero => simp [ramp,h]; linarith
  | succ i =>
    simp [ramp,h,show i < m by omega]
    linarith

lemma opposite {a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ua : a ≤ 2) (ub : b ≤ 2) {s t : Bool} (h : s ≠ t) :
    |val s a + val t b| ≤ 2+d := by
  cases s <;> cases t <;> first | contradiction | (simp [val,abs_le]; constructor <;> linarith)

lemma loose {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : a+b ≤ 2+d) (s t : Bool) :
    |val s a + val t b| ≤ 2+d := by
  cases s <;> cases t <;> simp [val,abs_le] <;> constructor <;> linarith

lemma forced {a b : ℝ} {s t : Bool} (z : 2+d < a+b)
    (h : |val s a + val t b| ≤ 2+d) : s ≠ t := by
  rintro rfl
  cases s <;> simp [val,abs_le] at h <;> linarith

def flip (k : ℕ) (s : Signs) : Signs := fun i => if i < k then !(s i) else s i

lemma flipCost (P : Arm) (s : Signs) (k : ℕ) : cost P s (flip k s) ≤ k := by
  unfold cost
  calc
    _ = ∑ i ∈ range P.n, if i < k then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      unfold flip
      by_cases h : i < k <;> simp [h]
    _ = ((range P.n).filter (fun i => i < k)).card := by rw [← sum_filter]; simp
    _ ≤ k := by
      exact (card_le_card (show (range P.n).filter (fun i => i < k) ⊆ range k from
        fun _ hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range k)

lemma repair (hd : 0 ≤ d) (nr : ¬ Rigid P d m) {s : Signs} (g : Good P d s)
    {w : ℝ} (hw : 0 ≤ w) (uw : w ≤ 1) (u : Bool) :
    ∃ t, Fits P d w t u ∧ cost P s t < m := by
  unfold Rigid at nr
  push Not at nr
  obtain ⟨k,hk,z⟩ := nr
  by_cases eq : s 0 = u
  · refine ⟨flip k s,⟨?_,?_⟩,lt_of_le_of_lt (flipCost P s k) hk⟩
    · intro i
      have old := g i
      by_cases e : k = i+1
      · subst k
        simp at z
        exact loose (P.pos i).2 (P.pos _).1 z _ _
      by_cases l : i < k
      · have l' : i+1 < k := by omega
        have neg (s : Bool) (a : ℝ) : val (!s) a = -val s a := by cases s <;> simp [val]
        simp only [flip, ite_eq_left l, ite_eq_left l',neg, ← neg_add,abs_neg]
        exact old
      · simpa [flip,l,show ¬ i+1 < k by omega] using old
    · by_cases e : k = 0
      · subst k
        simp at z
        exact loose (P.pos _).1 hw (by linarith) _ _
      apply opposite hd (P.pos _).1 hw (bounds _ _).1 (by linarith)
      simp [flip,show 0 < k by omega,eq]
  · exact ⟨s,⟨g,opposite hd (P.pos _).1 hw (bounds _ _).1 (by linarith) eq⟩,
      by simp [cost]; omega⟩

/-- The light endpoint is named P. The heavy endpoint keeps all its signs. -/
theorem upper (hd : 0 ≤ d) (nr : ¬ Rigid P d m) {Q : Arm} {s t : Signs}
    (g : Good P d s) (f : Good Q d t) {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (ord : w ≤ v) (unit : w^2 + v^2 ≤ 2) (pol : Bool) :
    ∃ p, Joined P Q d w v pol p t ∧ cost P s p < m := by
  have uw : w ≤ 1 := by nlinarith
  have uv : v ≤ 2 := by nlinarith [sq_nonneg (v-1),sq_nonneg w]
  obtain ⟨p,h,k⟩ := repair hd nr g hw uw (if pol then !(t 0) else t 0)
  refine ⟨p,⟨_,h,f,opposite hd (Q.pos _).1 hv (bounds _ _).1 uv ?_⟩,k⟩
  cases pol <;> cases t 0 <;> decide

def alt : Signs
  | 0 => true
  | i+1 => !(alt i)

lemma feasible (P : Arm) (hd : 0 ≤ d) (pol : Bool) :
    ∃ s t, Joined P P d 1 1 pol s t := by
  have aux : ∀ u : Bool, ∃ s, Fits P d 1 s u := by
    intro u
    refine ⟨fun i => if u then !(alt i) else alt i,?_,?_⟩
    · intro i
      apply opposite hd (P.pos _).2 (P.pos _).1 (bounds _ _).2 (bounds _ _).1
      simp only [alt]
      cases u <;> cases alt i <;> decide
    · apply opposite hd (P.pos _).1 (by norm_num) (bounds _ _).1 (by norm_num)
      cases u <;> decide
  obtain ⟨s,a⟩ := aux true
  obtain ⟨t,b⟩ := aux (if pol then true else !true)
  exact ⟨s,t,true,a,b⟩

lemma rigidFlip (r : Rigid P d m) {s t : Signs} {u v : Bool}
    (a : Fits P d 1 s u) (b : Fits P d 1 t v) (i : ℕ) (hi : i < m) :
    (s i = t i) ↔ u = v := by
  induction i with
  | zero =>
    have h := r 0 hi
    simp only [ite_true,add_comm (1:ℝ)] at h
    have f := forced h a.2
    have g := forced h b.2
    revert f g
    cases s 0 <;> cases t 0 <;> cases u <;> cases v <;> decide
  | succ i ih =>
    have h := r (i+1) hi
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at h
    have f := forced h (a.1 i)
    have g := forced h (b.1 i)
    rw [← ih (by omega)]
    revert f g
    cases s i <;> cases t i <;> cases s (i+1) <;> cases t (i+1) <;> decide

/-- Opposite bridge polarities on the same two arms, arbitrary feasible snapshots. -/
theorem lower (r : Rigid P d P.n) {s t p q : Signs}
    (a : Joined P P d 1 1 true s t) (b : Joined P P d 1 1 false p q) :
    cost P s p + cost P t q = P.n := by
  obtain ⟨u,h,k⟩ := a
  obtain ⟨v,f,g⟩ := b
  unfold cost
  rw [← sum_add_distrib]
  trans ∑ _i ∈ range P.n, (1:ℕ)
  · apply sum_congr rfl
    intro i hi
    rw [if_congr (rigidFlip r h f i (mem_range.mp hi)) rfl rfl,
        if_congr (rigidFlip r k g i (mem_range.mp hi)) rfl rfl]
    cases u <;> cases v <;> decide
  · simp

theorem necessity (hd : 0 ≤ d) (h : Hard d m) : ∃ P, Rigid P d m := by
  obtain ⟨P,Q,s,t,w,v,pol,a,b,c,g,f,_,z⟩ := h
  refine ⟨P,?_⟩
  by_contra nr
  obtain ⟨p,j,k⟩ := upper hd nr g f a (a.trans b) b c pol
  have x := z p t j
  have y : cost Q t t = 0 := by simp [cost]
  omega

theorem sufficiency (hd : 0 ≤ d) (r : Rigid P d P.n) : Hard d P.n := by
  obtain ⟨s,t,j⟩ := feasible P hd true
  obtain ⟨u,a,b⟩ := j
  exact ⟨P,P,s,t,1,1,false,by norm_num,le_rfl,by norm_num,a.1,b.1,feasible P hd false,
    fun _ _ h => (lower r ⟨u,a,b⟩ h).ge⟩

theorem phase (hd : 0 < d) (hm : 0 < m) :
    (32*d*(m:ℝ)^2 ≤ 1 → Hard d m) ∧ (Hard d m → d*(m:ℝ)^2 ≤ 6) := by
  refine ⟨fun h => sufficiency (P := ramp m d hd h) hd.le (rampRigid hd h),?_⟩
  intro h
  obtain ⟨P,r⟩ := necessity hd.le h
  exact ceiling hd.le hm r

theorem critical (m : ℕ) : Hard 0 m := by
  let t : ℝ := 1/(32*((m:ℝ)^2+1))
  have ht : 0 < t := by unfold t; positivity
  have small : 32*t*(m:ℝ)^2 ≤ 1 := by
    have x : t*(32*((m:ℝ)^2+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  apply sufficiency (P := ramp m t ht small) le_rfl
  intro i h
  have k := rampRigid ht small i h
  linarith

def trim (P : Arm) (m : ℕ) : Arm where
  n := m
  a i := if i < m then P.a i else 0
  b i := if i < m then P.b i else 0
  pos i := by split; exact P.pos i; simp
  unit i := by split; exact P.unit i; norm_num
  pad i hi := by simp [Nat.not_lt.mpr hi]

theorem exactCriterion (hd : 0 ≤ d) : Hard d m ↔ ∃ P, P.n = m ∧ Rigid P d m := by
  constructor
  · intro h
    obtain ⟨P,r⟩ := necessity hd h
    refine ⟨trim P m,rfl,?_⟩
    intro i hi
    simpa [trim,hi,show i-1 < m by omega] using r i hi
  · rintro ⟨P,rfl,h⟩
    exact sufficiency hd h

end
end Phase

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

