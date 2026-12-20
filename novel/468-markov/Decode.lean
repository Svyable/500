import Glue

namespace Markov

def code (m z w : Int) := 3*m*z+2*w

/-- A is the smaller norm radius. The known ordered pair (u,v)
has norm B², where AB=m². -/
def residue (m A u v : Int) := (-(9*A*A*code m u v)) % delta m

def decode (m A u v : Int) : Int × Int :=
  let r := residue m A u v
  (r / (12*m), r % (12*m) / 8)

private theorem window {m A z w : Int} (hm : 2 ≤ m) (ha : 0 < A) (small : A ≤ m)
    (hz : 0 < z) (hw : 0 < w) (h : N m z w = A*A) :
    0 < 4*code m z w ∧ 8*code m z w < delta m ∧ 8*w < 12*m := by
  have m2 := Int.mul_self_le_mul_self (by omega) small
  have zz := Int.mul_self_le_mul_self (show (0:Int) ≤ 1 by decide) (show 1 ≤ z by omega)
  have ww := Int.mul_self_le_mul_self (show (0:Int) ≤ 1 by decide) (show 1 ≤ w by omega)
  have sq := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 0) (show 0 ≤ w-1 by omega)
  have mz := Int.mul_pos (by omega : 0 < m) hz
  have mw := Int.mul_pos (by omega : 0 < m) hw
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w by omega) (Int.le_of_lt mz)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.le_of_lt mw)
  unfold N at h
  have h3 : 3 ≤ m := by
    apply Int.le_of_not_gt
    intro bad
    have : m=2 := by omega
    subst m
    have := Int.mul_pos hz hw
    grind
  have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) h3
  have bound : w < m := by
    apply Int.lt_of_not_ge
    intro le
    have := Int.mul_self_le_mul_self (by omega) le
    have := Int.mul_pos mz hw
    grind
  unfold code delta
  grind

/-- No cancellation of 2 modulo the determinant is required. -/
theorem unpack {m A B u v z w p : Int} (hm : 2 ≤ m) (ha : 0 < A) (small : A ≤ m)
    (ab : A*B=m*m) (hz : 0 < z) (hw : 0 < w) (h : N m z w = A*A)
    (eq : A*code m u v+B*code m z w=delta m*p) :
    residue m A u v = 4*code m z w ∧
    2*residue m A u v < delta m ∧ decode m A u v = (z,w) := by
  obtain ⟨pos,half,low⟩ := window hm ha small hz hw h
  have id : -(9*A*A*code m u v) = 4*code m z w + delta m*(code m z w-9*A*p) := by
    have := congrArg (fun t => 9*A*t) eq
    have := congrArg (fun t => 9*t*code m z w) ab
    unfold delta at *
    grind
  have r : residue m A u v = 4*code m z w := by
    unfold residue
    rw [id,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨r,by omega,?_⟩
  simp only [decode]
  rw [r,show 4*code m z w=8*w+12*m*z by unfold code; grind,
    Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) low,
    Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) low,
    Int.mul_ediv_cancel_left _ (by decide : (8:Int) ≠ 0),Int.zero_add]

private theorem line {m A B x y z w : Int} (align : Aligned m (A*x) (A*y) (B*z) (B*w)) :
    ∃ p, A*code m y x+B*code m z w=delta m*p := by
  obtain ⟨_,_,_,e,f,_⟩ := align
  refine ⟨coord m (A*y+B*z) (B*w+A*x),?_⟩
  have := congrArg (fun t => 3*m*t) e
  unfold code delta
  grind

theorem balanced_impossible {m u v z w p : Int} (hm : 2 ≤ m)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (h : N m u v=m*m) (g : N m z w=m*m)
    (eq : m*code m u v+m*code m z w=delta m*p) : False := by
  obtain ⟨a,b,_⟩ := window hm (by omega) (by omega) hu hv h
  obtain ⟨c,d,_⟩ := window hm (by omega) (by omega) hz hw g
  have dvd : delta m ∣ 4*code m u v+4*code m z w := by
    refine ⟨9*m*p-code m u v-code m z w,?_⟩
    have := congrArg (fun t => 9*m*t) eq
    unfold delta at *
    grind
  have := Int.le_of_dvd (by omega) dvd
  omega

/-- Only the witness of the larger norm is quantified. The disjunction
records which of the two ordered blocks has the smaller radius. -/
def Single (m : Int) : Prop :=
  ∃ A B u v : Int, 0 < A ∧ A < m ∧ A*B=m*m ∧ 0 < u ∧ 0 < v ∧ N m u v=B*B ∧
    let (z,w) := decode m A u v
    0 < z ∧ 0 < w ∧ N m z w=A*A ∧
      (Aligned m (A*v) (A*u) (B*z) (B*w) ∨ Aligned m (B*w) (B*z) (A*u) (A*v))

private theorem singleOfLine {m A B u v z w p : Int} (hm : 2 ≤ m)
    (ha : 0 < A) (small : A ≤ m) (ab : A*B=m*m)
    (hu : 0 < u) (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (h : N m u v=B*B) (g : N m z w=A*A)
    (eq : A*code m u v+B*code m z w=delta m*p)
    (align : Aligned m (A*v) (A*u) (B*z) (B*w) ∨ Aligned m (B*w) (B*z) (A*u) (A*v)) :
    Single m := by
  have lt : A < m := by
    rcases Int.lt_or_eq_of_le small with l|e
    · exact l
    subst A
    have := Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0) ab
    subst B
    exact False.elim (balanced_impossible hm hu hv hz hw h g eq)
  refine ⟨A,B,u,v,ha,lt,ab,hu,hv,h,?_⟩
  rw [(unpack hm ha small ab hz hw g eq).2.2]
  exact ⟨hz,hw,g,align⟩

private theorem flipN (m u v : Int) : N m u v = N m v u := by unfold N; grind

theorem single_iff_paired {m : Int} (hm : 2 ≤ m) : Single m ↔ Paired m := by
  constructor
  · rintro ⟨A,B,u,v,ha,_,ab,hu,hv,h,rest⟩
    have hb := Int.pos_of_mul_pos_right (show 0 < A*B by rw [ab]; exact Int.mul_pos (by omega) (by omega)) ha
    obtain ⟨z,w,e⟩ : ∃ z w, decode m A u v = (z,w) := ⟨_,_,rfl⟩
    rw [e] at rest
    obtain ⟨hz,hw,g,l|r⟩ := rest
    · exact ⟨A,B,v,u,z,w,ha,hb,ab,hv,hu,hz,hw,(flipN _ _ _).trans h,g,l⟩
    · exact ⟨B,A,w,z,u,v,hb,ha,by rw [Int.mul_comm,ab],hw,hz,hu,hv,(flipN _ _ _).trans g,h,r⟩
  · rintro ⟨A,B,x,y,z,w,ha,hb,ab,hx,hy,hz,hw,h,g,al⟩
    obtain ⟨p,eq⟩ := line al
    rw [flipN] at h
    by_cases small : A ≤ m
    · exact singleOfLine hm ha small ab hy hx hz hw h g eq (.inl al)
    have sm : B ≤ m := by
      apply Int.le_of_not_gt
      intro bad
      have := Int.mul_lt_mul_of_pos_left bad ha
      have := Int.mul_lt_mul_of_pos_right (show m < A by omega) (show 0 < m by omega)
      omega
    rw [Int.mul_comm] at ab
    rw [Int.add_comm] at eq
    exact singleOfLine hm hb sm ab hz hw hy hx g h eq (.inr al)

theorem single_iff_collision {m : Nat} (hm : 2 ≤ m) :
    Single m ↔ ∃ a b c d, Triple a b m ∧ Triple c d m ∧ ¬(a=c ∧ b=d) :=
  (single_iff_paired (by omega)).trans (paired_iff_collision hm)

theorem single_iff_two_pass {m : Nat} (hm : 2 ≤ m) :
    Single m ↔ ∃ t u, Pass m t ∧ Pass m u ∧ ¬(m:Int)*m ∣ t-u :=
  (single_iff_paired (by omega)).trans (paired_iff_two_pass hm)

end Markov
