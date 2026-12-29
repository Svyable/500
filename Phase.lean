module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp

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

lemma triangle (P : Arm) (s x p : Signs) :
    cost P s p ≤ cost P s x + cost P x p := by
  unfold cost
  rw [← sum_add_distrib]
  generalize range P.n = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    apply Nat.add_le_add _ ih
    cases s i <;> cases x i <;> cases p i <;> decide

/-- A deletion followed by an insertion. Even the intermediate signs are unrestricted. -/
theorem switchCost (hd : 0 ≤ d) (hard : Hard d m) :
    ∃ P : Arm, P.n = m ∧ (∀ pol, ∃ s t, Joined P P d 1 1 pol s t) ∧
      ∀ s t p q x y, Joined P P d 1 1 true s t → Joined P P d 1 1 false p q →
        cost P s p + cost P t q = m ∧
        m ≤ (cost P s x + cost P t y) + (cost P x p + cost P y q) := by
  obtain ⟨P,rfl,r⟩ := (exactCriterion hd).mp hard
  refine ⟨P,rfl,feasible P hd,?_⟩
  intro s t p q x y a b
  have z := lower r a b
  exact ⟨z,by have := triangle P s x p; have := triangle P t y q; omega⟩

end
end Phase

#print axioms Phase.exactCriterion
#print axioms Phase.phase
#print axioms Phase.critical
#print axioms Phase.switchCost
#print axioms Phase.upper
#print axioms Phase.lower
