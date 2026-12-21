import Fourth

namespace Markov

/-- Mutating the last coordinate preserves positivity and the equation. -/
private theorem turn {a b m : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (e : a*a+b*b+m*m=3*m*a*b) :
    1 ≤ 3*a*b-m ∧ a*a+(3*a*b-m)*(3*a*b-m)+b*b=3*b*a*(3*a*b-m) := by
  constructor
  · have := Int.mul_pos (show 0 < a by omega) (show 0 < a by omega)
    have := Int.mul_pos (show 0 < b by omega) (show 0 < b by omega)
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_le_mul_of_nonneg_left (show 3*a*b-m ≤ 0 by omega) (show 0 ≤ m by omega)
    grind
  · grind

/-- Keep n fixed while reducing the larger of the other two coordinates. -/
private theorem descend {n a b : Int} (hn : 1 ≤ n) (ha : 1 ≤ a) (ab : a ≤ b)
    (e : a*a+b*b+n*n=3*n*a*b) :
    ∃ i j : Int, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ i*i+j*j+n*n=3*n*i*j := by
  by_cases stop : b ≤ n
  · exact ⟨a,b,ha,ab,stop,e⟩
  have cap : 2*(a*n) ≤ b := by
    by_cases le : a ≤ n
    · exact half (by omega) ha le (by omega) (by grind)
    · have t := half (m:=b) (by omega) hn (show n ≤ a by omega) ab (by grind)
      rw [Int.mul_comm a n]
      exact t
  have lt : a < b := by
    have := Int.mul_le_mul_of_nonneg_left hn (show 0 ≤ a by omega)
    grind
  obtain ⟨hp,eq⟩ := turn ha hn (show 1 ≤ b by omega) (by grind)
  have down : 3*a*n-b < b := by grind
  by_cases le : a ≤ 3*a*n-b
  · exact descend hn ha le eq
  · exact descend hn hp (show 3*a*n-b ≤ a by omega) (by grind)
termination_by b.natAbs
decreasing_by all_goals omega

/-- The fourth entry is itself the maximum of a sorted positive triple. -/
theorem entry_realized {a b m : Nat} (h : Triple a b m) :
    ∃ i j : Int, 1 ≤ i ∧ i ≤ j ∧ j ≤ entry a b m ∧
      i*i+j*j+entry a b m*entry a b m=3*entry a b m*i*j := by
  obtain ⟨ha,ab,bm,e⟩ := h
  have he := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he
  have pa : 1 ≤ (a:Int) := by omega
  obtain ⟨ph,eh⟩ := turn pa (show 1 ≤ (b:Int) by omega) (show 1 ≤ (m:Int) by omega) he
  obtain ⟨pj,ej⟩ := turn pa ph (show 1 ≤ (b:Int) by omega) eh
  obtain ⟨pn,en⟩ := turn pa pj ph ej
  unfold entry
  rw [show 3*((a:Int)*b)=3*(a:Int)*b by grind, fourth_steps]
  rcases Int.le_total (a:Int) (3*(a:Int)*(3*(a:Int)*b-m)-b) with le|le
  · exact descend pn pa le (by grind)
  · exact descend pn pj le (by grind)

set_option maxHeartbeats 2000000 in
private theorem small_table : ∀ i : Fin 4, ∀ j : Fin 15, ∀ n : Fin 29,
    let x := (i.val : Int)
    let y := (j.val : Int)
    let z := (n.val : Int)
    1 ≤ x → x ≤ y → y ≤ z → x*x+y*y+z*z=3*z*x*y →
    z=1 ∨ z=2 ∨ z=5 ∨ z=13 := by decide +kernel

theorem small_entry {a b m : Nat} (h : Triple a b m) (lt : entry a b m < 29) :
    entry a b m=1 ∨ entry a b m=2 ∨ entry a b m=5 ∨ entry a b m=13 := by
  obtain ⟨i,j,hi,ij,jn,e⟩ := entry_realized h
  by_cases big : 2 ≤ entry a b m
  · have cap := half big hi ij jn e
    have y : j < 15 := by
      have := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ j by omega)
      grind
    have x : i < 4 := by
      apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_le_mul bad (show 4 ≤ j by omega) (by omega) (by omega)
      grind
    have r := small_table ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩ ⟨(entry a b m).toNat,by omega⟩
    simp only [Int.toNat_of_nonneg (show 0 ≤ i by omega),
      Int.toNat_of_nonneg (show 0 ≤ j by omega),
      Int.toNat_of_nonneg (show 0 ≤ entry a b m by omega)] at r
    exact r hi ij jn e
  · omega

/-- Allowed shifts from one end of a four-step path to the other.
The first argument is the starting entry modulo 9, the second is
the change modulo 27. -/
def Shift (r s : Int) : Prop :=
  (r%3=0 ∧ s=0) ∨ (r=1 ∧ (s=12 ∨ s=6)) ∨
  (r=2 ∧ (s=3 ∨ s=6)) ∨ (r=4 ∧ (s=3 ∨ s=15)) ∨
  (r=5 ∧ (s=24 ∨ s=12)) ∨ (r=7 ∧ (s=24 ∨ s=21)) ∨
  (r=8 ∧ (s=21 ∨ s=15))

set_option maxHeartbeats 2000000 in
private theorem shift_table : ∀ i j k : Fin 9,
    let x := (i.val : Int)
    let y := (j.val : Int)
    let z := (k.val : Int)
    (x*x+y*y+z*z)%9=(3*z*x*y)%9 →
    Shift z ((-3*((2*x*y+3*x*x*z)%9))%27) := by
  unfold Shift
  decide +kernel

private theorem add9 {a b c d : Int} (h : a%9=c%9) (g : b%9=d%9) :
    (a+b)%9=(c+d)%9 := by omega

private theorem mul9 {a b c d : Int} (h : a%9=c%9) (g : b%9=d%9) :
    (a*b)%9=(c*d)%9 := by
  rw [Int.mul_emod a b, Int.mul_emod c d, h, g]

private theorem shift_of_eq {x y z w : Int} (e : x*x+y*y+z*z=3*z*x*y)
    (f : w=(9*(x*x)-2)*(3*(x*y)-z)-z) :
    Shift (z%9) ((w-z)%27) := by
  have hx : x%9=x%9%9 := by omega
  have hy : y%9=y%9%9 := by omega
  have hz : z%9=z%9%9 := by omega
  have three : (3:Int)%9=3%9 := rfl
  have two : (2:Int)%9=2%9 := rfl
  have l := add9 (add9 (mul9 hx hx) (mul9 hy hy)) (mul9 hz hz)
  have r := mul9 (mul9 (mul9 three hz) hx) hy
  have d := add9 (mul9 (mul9 two hx) hy) (mul9 (mul9 (mul9 three hx) hx) hz)
  have t := shift_table ⟨(x%9).toNat,by omega⟩ ⟨(y%9).toNat,by omega⟩
    ⟨(z%9).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ x%9 by omega),
    Int.toNat_of_nonneg (show 0 ≤ y%9 by omega),
    Int.toNat_of_nonneg (show 0 ≤ z%9 by omega)] at t
  rw [e] at l
  have result := t (l.symm.trans r)
  rw [← d] at result
  have eq : w-z = 27*((x*x)*(x*y))-3*(2*x*y+3*x*x*z) := by grind
  rw [show (w-z)%27=(-3*((2*x*y+3*x*x*z)%9))%27 by omega]
  exact result

/-- Each maximum allows at most two classes modulo 27. The same
restriction holds when the path is read from the opposite end. -/
theorem shifts {a b m : Nat} (h : Triple a b m) :
    Shift ((m:Int)%9) ((entry a b m-m)%27) ∧
    Shift (entry a b m%9) (((m:Int)-entry a b m)%27) := by
  obtain ⟨ha,ab,bm,e⟩ := h
  have he := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he
  refine ⟨shift_of_eq he rfl, ?_⟩
  have pa : 1 ≤ (a:Int) := by omega
  obtain ⟨ph,eh⟩ := turn pa (show 1 ≤ (b:Int) by omega) (show 1 ≤ (m:Int) by omega) he
  obtain ⟨pj,ej⟩ := turn pa ph (show 1 ≤ (b:Int) by omega) eh
  obtain ⟨_,en⟩ := turn pa pj ph ej
  unfold entry fourth
  apply shift_of_eq (x:=a) (y:=3*(a:Int)*(3*(a:Int)*b-m)-b)
  · grind
  · grind

private theorem small_residue {n m : Int}
    (s : n=1 ∨ n=2 ∨ n=5 ∨ n=13) (h : Shift (n%9) ((m-n)%27)) :
    (n=1 ∧ (m%27=13 ∨ m%27=7)) ∨ (n=2 ∧ (m%27=5 ∨ m%27=8)) ∨
    (n=5 ∧ (m%27=2 ∨ m%27=17)) ∨ (n=13 ∧ (m%27=16 ∨ m%27=1)) := by
  rcases s with rfl|rfl|rfl|rfl <;> unfold Shift at h <;> omega

theorem unique_below29 {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m)
    (l : entry a b m < 29) (r : entry c d m < 29) :
    a=c ∧ b=d := by
  have u := small_residue (small_entry h l) (shifts h).2
  have v := small_residue (small_entry g r) (shifts g).2
  apply unique_entry hm h g
  omega

/-- This criterion uses only the two first coordinates and m. -/
theorem unique_score29 {a b c d m : Nat} (hm : 8 ≤ m)
    (h : Triple a b m) (g : Triple c d m)
    (l : score m ((a:Int)*a) 29 < 0) (r : score m ((c:Int)*c) 29 < 0) :
    a=c ∧ b=d :=
  unique_below29 (by omega) h g
    ((entry_test (t:=29) (by omega) h (by omega)).2.mp l)
    ((entry_test (t:=29) (by omega) g (by omega)).2.mp r)

end Markov
