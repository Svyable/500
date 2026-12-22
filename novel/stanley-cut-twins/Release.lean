import PartitionMultiplicity

namespace CutTwins.Release
open CutTwins CutTwins.Graph CutTwins.Graph.Painted

/-- Ordinary uncoloured cut multiplicities, with the empty cut included. -/
def WitnessBelow (v m bound : Nat) : Prop :=
    ∃ a b : Tree, size a = v ∧ size b = v ∧
      (∀ x y, Reach (full a) x y) ∧ (∀ x y, Reach (full b) x y) ∧
      AcyclicByPeeling a ∧ AcyclicByPeeling b ∧
      (∀ x : V a, (neighbours x).length ≤ 3) ∧
      (∀ x : V b, (neighbours x).length ≤ 3) ∧
      ¬ Nonempty (UnrootedIso a b) ∧
      (∀ k ≤ m, ∀ parts, partitionCoeff a k parts = partitionCoeff b k parts) ∧
      v < bound

/-- The odd branch is 18 * 2^(m/2-1) for odd m ≥ 3. -/
def predicted (m : Nat) : Nat :=
  (if m % 2 = 0 then 6 else 9) * 2^(m/2) - 2

def Counterexample (v m : Nat) : Prop := WitnessBelow v m (predicted m)

theorem fourteen : Counterexample 511 14 := witness14
theorem thirty : Counterexample 8191 30 := conjecture15_falsifier

private theorem at_level (m n bound : Nat) (depth : m+2 ≤ 2^(n+1))
    (lt : 8 * 4^n - 1 < bound) : WitnessBelow (8 * 4^n - 1) m bound := by
  obtain ⟨sa,sb,ni,pc⟩ := book_tower n
  obtain ⟨ca,aa,da⟩ := ordinary_subcubic_tree (twins n).1
  obtain ⟨cb,ab,db⟩ := ordinary_subcubic_tree (twins n).2
  refine ⟨(twins n).1,(twins n).2,by omega,by omega,ca,cb,aa,ab,da,db,ni,?_,lt⟩
  intro k hk parts
  exact pc k (by omega) parts

private theorem bracket (m : Nat) : ∃ n : Nat, 2^n ≤ m+1 ∧ m+2 ≤ 2^(n+1) := by
  induction m with
  | zero => exact ⟨0,by decide⟩
  | succ m ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases h : m+3 ≤ 2^(n+1)
    · exact ⟨n,by omega,by omega⟩
    · refine ⟨n+1,by omega,?_⟩
      rw [Nat.pow_succ 2 (n+1)]
      omega

private theorem order_lt (m n : Nat) (lo : 2^n ≤ m+1) :
    8 * 4^n - 1 < 8 * ((m+1)*(m+1)) := by
  have eq : 4^n = 2^n * 2^n := Nat.mul_pow 2 2 n
  have h := Nat.mul_le_mul lo lo
  have p : 0 < 4^n := Nat.pow_pos (by decide)
  omega

/-- Every budget admits ordinary subcubic twins of quadratic order. -/
theorem quadratic (m : Nat) :
    ∃ v, WitnessBelow v m (8 * ((m+1)*(m+1))) := by
  obtain ⟨n,lo,hi⟩ := bracket m
  exact ⟨_,at_level m n _ hi (order_lt m n lo)⟩

private theorem dominates (m : Nat) (hm : 18 ≤ m) :
    8 * ((m+1)*(m+1)) ≤ predicted m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : m < 20
    · have cases : m = 18 ∨ m = 19 := by omega
      rcases cases with rfl|rfl <;> decide
    · obtain ⟨t,rfl⟩ : ∃ t : Nat, m = t + 2 := ⟨m-2,by omega⟩
      have prev := ih t (by omega) (by omega)
      have scale : predicted (t+2) = 2 * predicted t + 2 := by
        unfold predicted at prev ⊢
        rw [show (t+2)%2 = t%2 by omega,show (t+2)/2 = t/2+1 by omega,
          Nat.pow_succ,← Nat.mul_assoc]
        have := Nat.mul_le_mul (show 1 ≤ t+1 by omega) (show 1 ≤ t+1 by omega)
        omega
      have grow := Nat.mul_le_mul_right (t+1) (show 6 ≤ t+1 by omega)
      rw [show t+2+1 = t+1+2 by omega,Nat.add_mul,Nat.mul_add (t+1) (t+1) 2]
      omega

theorem thirteen : Counterexample 511 13 := at_level 13 3 (predicted 13) (by decide) (by decide)
theorem seventeen : Counterexample 2047 17 := at_level 17 4 (predicted 17) (by decide) (by decide)

/-- A counterexample for every m ≥ 17, with the quadratic bound on the
same pair of ordinary unrooted trees. -/
theorem eventual (m : Nat) (hm : 17 ≤ m) :
    ∃ v, v < 8 * ((m+1)*(m+1)) ∧ Counterexample v m := by
  by_cases h : m = 17
  · subst m
    exact ⟨2047,by decide,seventeen⟩
  obtain ⟨n,lo,hi⟩ := bracket m
  have lt := order_lt m n lo
  exact ⟨_,lt,at_level m n _ hi (Nat.lt_of_lt_of_le lt (dominates m (by omega)))⟩


theorem thirty_small : Counterexample 2047 30 :=
  at_level 30 4 (predicted 30) (by decide) (by decide)

theorem sixtyTwo : Counterexample 8191 62 :=
  at_level 62 5 (predicted 62) (by decide) (by decide)

private theorem scaled_bound (r m : Nat) (hm : 18 + 4*r ≤ m) :
    2^r * (8 * ((m+1)*(m+1))) ≤ predicted m := by
  induction r generalizing m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact dominates m (by omega)
  | succ r ih =>
    obtain ⟨t,rfl⟩ : ∃ t, m = t+4 := ⟨m-4,by omega⟩
    have prev := ih t (by omega)
    have scale : predicted (t+4) = 4 * predicted t + 6 := by
      have base := dominates t (by omega)
      have := Nat.mul_le_mul (show 1 ≤ t+1 by omega) (show 1 ≤ t+1 by omega)
      unfold predicted at base ⊢
      rw [show (t+4)%2 = t%2 by omega,show (t+4)/2 = t/2+2 by omega,
          Nat.pow_add,← Nat.mul_assoc]
      omega
    have slow : 8 * ((t+4+1)*(t+4+1)) ≤ 2 * (8 * ((t+1)*(t+1))) := by
      have := Nat.mul_le_mul_right (t+1) (show 10 ≤ t+1 by omega)
      rw [show t+4+1 = t+1+4 by omega,Nat.add_mul,Nat.mul_add (t+1) (t+1) 4]
      omega
    have h := Nat.mul_le_mul_left (2^(r+1)) slow
    refine Nat.le_trans h ?_
    rw [Nat.pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_assoc 2,
        ← Nat.mul_assoc (2^r) 2, Nat.mul_comm (2^r) 2, Nat.mul_assoc 2]
    omega

/-- The same witnesses improve on the proposal by a factor exceeding 2^r
at every budget from 18+4r onwards. -/
theorem factor_gap (r m : Nat) (hm : 18 + 4*r ≤ m) :
    ∃ v, 2^r * v < predicted m ∧ v < 8 * ((m+1)*(m+1)) ∧ Counterexample v m := by
  obtain ⟨v,lt,w⟩ := eventual m (by omega)
  exact ⟨v,Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by decide)))
    (scaled_bound r m hm),lt,w⟩

private def quadraticSize (m : Nat) : Nat := 8 * ((m+1)*(m+1))

private theorem predicted_three_steps (t : Nat) :
    8 * predicted t ≤ 3 * predicted (t+3) := by
  have hp : 0 < 2 ^ (t/2) := Nat.pow_pos (by decide)
  unfold predicted
  by_cases he : t % 2 = 0
  · have ho : ¬ (t+3) % 2 = 0 := by omega
    rw [if_pos he, if_neg ho, show (t+3)/2 = t/2+1 by omega, Nat.pow_succ]
    omega
  · have he' : (t+3) % 2 = 0 := by omega
    rw [if_neg he, if_pos he', show (t+3)/2 = t/2+2 by omega, Nat.pow_add]
    change 8 * (9 * 2^(t/2) - 2) ≤ 3 * (6 * (2^(t/2) * 4) - 2)
    omega

private theorem quadratic_three_steps (t : Nat) (ht : 19 ≤ t) :
    3 * quadraticSize (t+3) ≤ 4 * quadraticSize t := by
  have aux (n : Nat) (hn : 20 ≤ n) :
      3 * (8 * ((n+3)*(n+3))) ≤ 4 * (8 * (n*n)) := by
    have hmul := Nat.mul_le_mul_right n hn
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  simpa only [quadraticSize, show t+3+1 = t+1+3 by omega] using
    aux (t+1) (by omega)

private theorem scaled_bound_three (r m : Nat) (hm : 19 + 3*r ≤ m) :
    2^r * quadraticSize m ≤ predicted m := by
  induction r generalizing m with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    exact dominates m (by omega)
  | succ r ih =>
    obtain ⟨t,rfl⟩ : ∃ t : Nat, m = t+3 := ⟨m-3,by omega⟩
    have prev := ih t (by omega)
    have slow := quadratic_three_steps t (by omega)
    have scale := predicted_three_steps t
    have grow : 3 * (2^(r+1) * quadraticSize (t+3)) ≤ 8 * (2^r * quadraticSize t) := by
      calc
        _ = (2^r * 2) * (3 * quadraticSize (t+3)) := by
          rw [Nat.pow_succ]
          ac_rfl
        _ ≤ (2^r * 2) * (4 * quadraticSize t) := Nat.mul_le_mul_left _ slow
        _ = (2 * 4) * (2^r * quadraticSize t) := by ac_rfl
        _ = _ := rfl
    omega

/-- The same ordinary trees improve on the proposed minimum by a factor
exceeding `2^r` at every budget starting at `19 + 3*r`. -/
theorem factor_gap_three (r m : Nat) (hm : 19 + 3*r ≤ m) :
    ∃ v, 2^r * v < predicted m ∧ v < 8 * ((m+1)*(m+1)) ∧ Counterexample v m := by
  obtain ⟨v, lt, w⟩ := eventual m (by omega)
  exact ⟨v, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by decide)))
    (scaled_bound_three r m hm), lt, w⟩

#print axioms factor_gap_three
#print axioms factor_gap
#print axioms thirty_small
#print axioms sixtyTwo
#print axioms thirteen
#print axioms seventeen
#print axioms quadratic
#print axioms eventual
#print axioms fourteen
#print axioms thirty
#print axioms CutTwins.Graph.Painted.book_tower
end CutTwins.Release
