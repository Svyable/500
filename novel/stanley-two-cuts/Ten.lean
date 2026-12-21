import Singleton

namespace Fringe
set_option maxHeartbeats 30000000

/-- The common histogram and disjoint packing bound the difference.
For j ≤ 2i each j contains at most one i. -/
theorem swing {n i j r m x y : Int} (hi : 0 < i) (hj : 0 < j)
    (xr : x ≤ r) (xm : x ≤ m) (y0 : 0 ≤ y)
    (space : i * (m-y) + j*r < n) : (i+j)*(x-y) < n := by
  have u := Int.mul_le_mul_of_nonneg_left (show x-y ≤ m-y by omega) (by omega : 0 ≤ i)
  have v := Int.mul_le_mul_of_nonneg_left (show x-y ≤ r by omega) (by omega : 0 ≤ j)
  rw [Int.add_mul]
  omega

/-- Differences on large orders form a cut on the orders occurring once.
The two Bool values encode chain membership in each tree. -/
def cross (active color : Nat → Bool) (i j : Nat) : Bool :=
  active i && active j && (color i != color j)

structure Geometry (n : Nat) (d : Table) : Prop where
  bound : ∀ i j : Nat, 1 ≤ i → i < j → j ≤ 2*i →
    -((n : Int)) < ((i : Int)+j)*d i j ∧ ((i : Int)+j)*d i j < (n : Int)
  chains : ∃ active color : Nat → Bool, ∀ i j, i < j → n ≤ 3*i →
    (d i j ≠ 0 ↔ cross active color i j = true)

theorem triangle {n : Nat} {d : Table} (g : Geometry n d)
    (i j k : Nat) (a : i < j) (b : j < k) (c : n ≤ 3*i) :
    d i j = 0 ∨ d i k = 0 ∨ d j k = 0 := by
  obtain ⟨s,f,h⟩ := g.chains
  by_cases x : d i j = 0
  · exact .inl x
  by_cases y : d i k = 0
  · exact .inr (.inl y)
  right; right
  by_cases z : d j k = 0
  · exact z
  have u := (h i j a c).mp x
  have v := (h i k (by omega) c).mp y
  have w := (h j k b (by omega)).mp z
  cases hi : f i <;> cases hj : f j <;> cases hk : f k <;>
    simp [cross, hi, hj, hk] at u v w

theorem bridge {n : Nat} {d : Table} (g : Geometry n d)
    (i j k l : Nat) (a : i < j) (b : j < k) (c : k < l) (e : n ≤ 3*i) :
    d i j = 0 ∨ d k l = 0 ∨ d j k ≠ 0 ∨ d j l ≠ 0 := by
  obtain ⟨s,f,h⟩ := g.chains
  by_cases x : d i j = 0
  · exact .inl x
  by_cases y : d k l = 0
  · exact .inr (.inl y)
  have u := (h i j a e).mp x
  have v := (h k l c (by omega)).mp y
  right; right
  rw [h j k b (by omega), h j l (by omega) (by omega)]
  simp [cross] at u v
  cases hj : f j <;> cases hk : f k <;> cases hl : f l <;>
    simp_all [cross]

theorem bridge2 {n : Nat} {d : Table} (g : Geometry n d)
    (i j k l : Nat) (a : i < j) (b : j < k) (c : k < l) (e : n ≤ 3*i) :
    d i k = 0 ∨ d j l = 0 ∨ d j k ≠ 0 ∨ d k l ≠ 0 := by
  obtain ⟨s,f,h⟩ := g.chains
  by_cases x : d i k = 0
  · exact .inl x
  by_cases y : d j l = 0
  · exact .inr (.inl y)
  have u := (h i k (by omega) e).mp x
  have v := (h j l (by omega) (by omega)).mp y
  right; right
  rw [h j k b (by omega), h k l c (by omega)]
  simp [cross] at u v
  cases hj : f j <;> cases hk : f k <;> cases hl : f l <;>
    simp_all [cross]

theorem obstruction {d : Table} (g : Geometry 21 d) (a b c e : Int)
    (p : d 9 10 = -a-b+e) (q : d 8 10 = c) (r : d 7 10 = a+c-e)
    (u : d 8 9 = a-e) (v : d 7 9 = -a+b) (w : d 7 8 = b-c+e)
    (z : d 6 7 = c-2*e) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have b67 := g.bound 6 7 (by decide) (by decide) (by decide)
  have b78 := g.bound 7 8 (by decide) (by decide) (by decide)
  have b79 := g.bound 7 9 (by decide) (by decide) (by decide)
  have b710 := g.bound 7 10 (by decide) (by decide) (by decide)
  have b89 := g.bound 8 9 (by decide) (by decide) (by decide)
  have b810 := g.bound 8 10 (by decide) (by decide) (by decide)
  have b910 := g.bound 9 10 (by decide) (by decide) (by decide)
  have t789 := triangle g 7 8 9 (by decide) (by decide) (by decide)
  have t7810 := triangle g 7 8 10 (by decide) (by decide) (by decide)
  have t7910 := triangle g 7 9 10 (by decide) (by decide) (by decide)
  have t8910 := triangle g 8 9 10 (by decide) (by decide) (by decide)
  have w0 := bridge g 7 8 9 10 (by decide) (by decide) (by decide) (by decide)
  have w1 := bridge2 g 7 8 9 10 (by decide) (by decide) (by decide) (by decide)
  omega

theorem ten19 {d : Table} (h : Kernel 19 9 d)
    (g : Geometry 19 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 9) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.rim 1 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e19
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.rim 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.rim 3 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e38 := h.rim 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e38
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.rim 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e47 := h.rim 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.rim 5 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have e56 := h.rim 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e57 := h.rim 5 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e57
  have e66 := h.rim 6 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have cap := g.bound 7 9 (by decide) (by decide) (by decide)
  have kill : d 7 9 = 0 := by omega
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten20 {d : Table} (h : Kernel 20 9 d)
    (g : Geometry 20 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 9) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.rim 1 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 10 (by decide), h.absent 9 10 (by decide)] at e19
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.rim 2 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 10 (by decide), h.absent 2 10 (by decide)] at e28
  have e29 := h.rim 2 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e29
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.rim 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 10 (by decide), h.absent 7 10 (by decide)] at e37
  have e38 := h.rim 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.rim 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 10 (by decide), h.absent 6 10 (by decide)] at e46
  have e47 := h.rim 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e48 := h.rim 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e48
  have e55 := h.rim 5 5 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 10 (by decide), h.diag] at e55
  have e56 := h.rim 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e57 := h.rim 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have e67 := h.rim 6 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e67
  have tri := triangle g 7 8 9 (by decide) (by decide) (by decide)
  have kill : d 8 9 = 0 := by omega
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten21 {d : Table} (h : Kernel 21 10 d)
    (g : Geometry 21 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.rim 1 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.rim 2 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.rim 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e39 := h.rim 3 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e39
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.rim 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e48 := h.rim 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.rim 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e57 := h.rim 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e58 := h.rim 5 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e58
  have e66 := h.rim 6 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have e67 := h.rim 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e77 := h.rim 7 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e77
  have kill : d 3 7 = 0 ∧ d 2 7 = 0 ∧ d 2 6 = 0 ∧ d 2 5 = 0 := by
    apply obstruction g
    · show d 9 10 = -d 3 7 - d 2 7 + d 2 5; omega
    · show d 8 10 = d 2 6; omega
    · show d 7 10 = d 3 7 + d 2 6 - d 2 5; omega
    · show d 8 9 = d 3 7 - d 2 5; omega
    · show d 7 9 = -d 3 7 + d 2 7; omega
    · show d 7 8 = d 2 7 - d 2 6 + d 2 5; omega
    · show d 6 7 = d 2 6 - 2*d 2 5; omega
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten22 {d : Table} (h : Kernel 22 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.rim 1 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.rim 2 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.rim 2 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.rim 3 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.rim 3 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.rim 4 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.rim 4 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e49 := h.rim 4 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e49
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.rim 5 6 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.rim 5 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e58 := h.rim 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have e67 := h.rim 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e68 := h.rim 6 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e68
  have e77 := h.rim 7 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e77
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten23 {d : Table} (h : Kernel 23 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.split 1 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.split 2 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.rim 2 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 11 (by decide), h.absent 10 11 (by decide)] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.split 3 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.rim 3 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 3 11 (by decide)] at e39
  have e310 := h.rim 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e310
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.split 4 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.rim 4 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.absent 4 11 (by decide)] at e48
  have e49 := h.rim 4 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.split 5 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.rim 5 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 11 (by decide), h.absent 7 11 (by decide)] at e57
  have e58 := h.rim 5 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e59 := h.rim 5 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e59
  have e66 := h.rim 6 6 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 11 (by decide), h.diag] at e66
  have e67 := h.rim 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e68 := h.rim 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e77 := h.rim 7 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e77
  have e78 := h.rim 7 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e78
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten24 {d : Table} (h : Kernel 24 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.split 1 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.split 2 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.rim 2 10 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 12 (by decide), h.absent 10 12 (by decide)] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.split 3 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.rim 3 9 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 12 (by decide), h.absent 3 12 (by decide)] at e39
  have e310 := h.rim 3 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 11 (by decide), h.absent 3 11 (by decide)] at e310
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.split 4 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.rim 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 12 (by decide), h.absent 4 12 (by decide)] at e48
  have e49 := h.rim 4 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 4 11 (by decide)] at e49
  have e410 := h.rim 4 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e410
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.split 5 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.rim 5 7 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 12 (by decide), h.absent 7 12 (by decide)] at e57
  have e58 := h.rim 5 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.absent 5 11 (by decide)] at e58
  have e59 := h.rim 5 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 12 (by decide), h.diag] at e66
  have e67 := h.rim 6 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 11 (by decide), h.absent 7 11 (by decide)] at e67
  have e68 := h.rim 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e69 := h.rim 6 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e69
  have e77 := h.rim 7 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e77
  have e78 := h.rim 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e88 := h.rim 8 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e88
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten25 {d : Table} (h : Kernel 25 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.split 1 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.split 2 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.split 2 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 2 12 (by decide), h.absent 10 12 (by decide)] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.split 3 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.split 3 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 12 (by decide), h.absent 3 12 (by decide)] at e39
  have e310 := h.rim 3 10 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 12 (by decide), h.absent 3 12 (by decide)] at e310
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.split 4 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.split 4 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 12 (by decide), h.absent 4 12 (by decide)] at e48
  have e49 := h.rim 4 9 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 12 (by decide), h.absent 4 12 (by decide)] at e49
  have e410 := h.rim 4 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 11 (by decide), h.absent 4 11 (by decide)] at e410
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.split 5 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.split 5 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 12 (by decide), h.absent 7 12 (by decide)] at e57
  have e58 := h.rim 5 8 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 12 (by decide), h.absent 5 12 (by decide)] at e58
  have e59 := h.rim 5 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 5 11 (by decide)] at e59
  have e510 := h.rim 5 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e510
  have e66 := h.split 6 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 6 12 (by decide), h.diag] at e66
  have e67 := h.rim 6 7 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 12 (by decide), h.absent 7 12 (by decide)] at e67
  have e68 := h.rim 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.absent 6 11 (by decide)] at e68
  have e69 := h.rim 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e77 := h.rim 7 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 7 11 (by decide), h.diag] at e77
  have e78 := h.rim 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e79 := h.rim 7 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e79
  have e88 := h.rim 8 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e88
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten26 {d : Table} (h : Kernel 26 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.split 1 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.split 2 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.split 2 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 2 12 (by decide), h.absent 10 12 (by decide)] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.split 3 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.split 3 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 12 (by decide), h.absent 3 12 (by decide)] at e39
  have e310 := h.rim 3 10 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 13 (by decide), h.absent 3 13 (by decide)] at e310
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.split 4 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.split 4 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 12 (by decide), h.absent 4 12 (by decide)] at e48
  have e49 := h.rim 4 9 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 13 (by decide), h.absent 4 13 (by decide)] at e49
  have e410 := h.rim 4 10 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 12 (by decide), h.absent 4 12 (by decide)] at e410
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.split 5 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.split 5 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 12 (by decide), h.absent 7 12 (by decide)] at e57
  have e58 := h.rim 5 8 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 13 (by decide), h.absent 5 13 (by decide)] at e58
  have e59 := h.rim 5 9 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 12 (by decide), h.absent 5 12 (by decide)] at e59
  have e510 := h.rim 5 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 11 (by decide), h.absent 5 11 (by decide)] at e510
  have e66 := h.split 6 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 6 12 (by decide), h.diag] at e66
  have e67 := h.rim 6 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 13 (by decide), h.absent 7 13 (by decide)] at e67
  have e68 := h.rim 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 12 (by decide), h.absent 6 12 (by decide)] at e68
  have e69 := h.rim 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 6 11 (by decide)] at e69
  have e610 := h.rim 6 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e610
  have e77 := h.rim 7 7 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 7 12 (by decide), h.diag] at e77
  have e78 := h.rim 7 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.absent 7 11 (by decide)] at e78
  have e79 := h.rim 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e88 := h.rim 8 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e88
  have e89 := h.rim 8 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e89
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem ten27 {d : Table} (h : Kernel 27 10 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 10) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have m6 := h.mass 6
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m6
  have m7 := h.mass 7
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m7
  have m8 := h.mass 8
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m8
  have m9 := h.mass 9
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m9
  have m10 := h.mass 10
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m10
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.split 1 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e15
  have e16 := h.split 1 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e16
  have e17 := h.split 1 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e17
  have e18 := h.split 1 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e18
  have e19 := h.split 1 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e19
  have e110 := h.split 1 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 1 11 (by decide), h.absent 10 11 (by decide)] at e110
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e26
  have e27 := h.split 2 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e28
  have e29 := h.split 2 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 11 (by decide), h.absent 2 11 (by decide)] at e29
  have e210 := h.split 2 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 2 12 (by decide), h.absent 10 12 (by decide)] at e210
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e37
  have e38 := h.split 3 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 11 (by decide), h.absent 3 11 (by decide)] at e38
  have e39 := h.split 3 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 12 (by decide), h.absent 3 12 (by decide)] at e39
  have e310 := h.split 3 10 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 10 13 (by decide), h.absent 3 13 (by decide)] at e310
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e46
  have e47 := h.split 4 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 11 (by decide), h.absent 7 11 (by decide)] at e47
  have e48 := h.split 4 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 12 (by decide), h.absent 4 12 (by decide)] at e48
  have e49 := h.split 4 9 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 9 13 (by decide), h.absent 4 13 (by decide)] at e49
  have e410 := h.rim 4 10 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 13 (by decide), h.absent 4 13 (by decide)] at e410
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e55
  have e56 := h.split 5 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 11 (by decide), h.absent 6 11 (by decide)] at e56
  have e57 := h.split 5 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 12 (by decide), h.absent 7 12 (by decide)] at e57
  have e58 := h.split 5 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 13 (by decide), h.absent 5 13 (by decide)] at e58
  have e59 := h.rim 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 13 (by decide), h.absent 5 13 (by decide)] at e59
  have e510 := h.rim 5 10 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 12 (by decide), h.absent 5 12 (by decide)] at e510
  have e66 := h.split 6 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 6 12 (by decide), h.diag] at e66
  have e67 := h.split 6 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 6 13 (by decide), h.absent 7 13 (by decide)] at e67
  have e68 := h.rim 6 8 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 13 (by decide), h.absent 6 13 (by decide)] at e68
  have e69 := h.rim 6 9 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 12 (by decide), h.absent 6 12 (by decide)] at e69
  have e610 := h.rim 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 10 11 (by decide), h.absent 6 11 (by decide)] at e610
  have e77 := h.rim 7 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 7 13 (by decide), h.diag] at e77
  have e78 := h.rim 7 8 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 12 (by decide), h.absent 7 12 (by decide)] at e78
  have e79 := h.rim 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 9 11 (by decide), h.absent 7 11 (by decide)] at e79
  have e710 := h.rim 7 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e710
  have e88 := h.rim 8 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 11 (by decide), h.diag] at e88
  have e89 := h.rim 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e99 := h.rim 9 9 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e99
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z19 : d 1 9 = 0 := by omega
  have z110 : d 1 10 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z29 : d 2 9 = 0 := by omega
  have z210 : d 2 10 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z39 : d 3 9 = 0 := by omega
  have z310 : d 3 10 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z49 : d 4 9 = 0 := by omega
  have z410 : d 4 10 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z59 : d 5 9 = 0 := by omega
  have z510 : d 5 10 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z69 : d 6 9 = 0 := by omega
  have z610 : d 6 10 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have z79 : d 7 9 = 0 := by omega
  have z710 : d 7 10 = 0 := by omega
  have z89 : d 8 9 = 0 := by omega
  have z810 : d 8 10 = 0 := by omega
  have z910 : d 9 10 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem tailTen {n : Nat} {d : Table} (h : Kernel n 10 d) (hn : 28 ≤ n)
    (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 10) : d a b = 0 := by
  suffices step : ∀ k i j, 11 ≤ j + k → 1 ≤ i → i < j → d i j = 0 by
    exact step 11 a b (by omega) ha hab
  intro k
  induction k with
  | zero =>
    intro i j hk _ _
    exact h.absent i j (by omega)
  | succ k ih =>
    intro i j hk hi ij
    by_cases top : 10 < j
    · exact h.absent i j top
    by_cases s : 2*(i+j) < n
    · have e := h.split i j hi (by omega) s
      rw [ih i (i+j) (by omega) hi (by omega), ih j (i+j) (by omega) (by omega) (by omega)] at e
      omega
    let c := n-i-j
    have eq : i+j+c = n := by unfold c; omega
    by_cases big : 10 < c
    · have e := h.rim i j c hi (by omega) (by omega) (by omega) eq
      rw [h.absent i c big, h.absent j c big] at e
      omega
    by_cases ic : i = c
    · have e := h.rim i i j hi (by omega) (by omega) (by omega) (by omega)
      rw [h.diag] at e
      omega
    have jc : j = c := by omega
    rw [← jc] at eq
    have e := h.rim i j j hi (by omega) (by omega) (by omega) eq
    rw [h.diag] at e
    omega

theorem recoverTen {n : Nat} {d t u : Table} {m r : Int}
    (h : Kernel n (min 10 ((n-1)/2)) d)
    (g : Geometry n d)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (pack : n = 15 → Packing t m r ∧ Packing u m r)
    {a b c : Int}
    (p17 : n = 17 → Eight 17 t a b c r ∧ Eight 17 u a b c r)
    (p18 : n = 18 → Eight 18 t a b c r ∧ Eight 18 u a b c r)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) : t i j = u i j := by
  suffices d i j = 0 by rw [diff i j lt] at this; omega
  by_cases big : min 10 ((n-1)/2) < j
  · exact h.absent i j big
  by_cases high : 28 ≤ n
  · rw [show min 10 ((n-1)/2) = 10 by omega] at h
    exact tailTen h high i j lo lt (by omega)
  by_cases hn5 : n = 5
  · subst n
    exact solve5 h i j lo lt (by omega)
  by_cases hn6 : n = 6
  · subst n
    exact solve6 h i j lo lt (by omega)
  by_cases hn7 : n = 7
  · subst n
    exact solve7 h i j lo lt (by omega)
  by_cases hn8 : n = 8
  · subst n
    exact solve8 h i j lo lt (by omega)
  by_cases hn9 : n = 9
  · subst n
    exact solve9 h i j lo lt (by omega)
  by_cases hn10 : n = 10
  · subst n
    exact solve10 h i j lo lt (by omega)
  by_cases hn11 : n = 11
  · subst n
    exact solve11 h i j lo lt (by omega)
  by_cases hn12 : n = 12
  · subst n
    exact solve12 h i j lo lt (by omega)
  by_cases hn13 : n = 13
  · subst n
    exact solve13 h i j lo lt (by omega)
  by_cases hn14 : n = 14
  · subst n
    exact solve14 h i j lo lt (by omega)
  by_cases hn15 : n = 15
  · subst n
    exact solve15 h (pack rfl).1 (pack rfl).2 diff i j lo lt (by omega)
  by_cases hn16 : n = 16
  · subst n
    exact solve16 h i j lo lt (by omega)
  by_cases hn17 : n = 17
  · subst n
    exact solve17 h (p17 rfl).1 (p17 rfl).2 diff i j lo lt (by omega)
  by_cases hn18 : n = 18
  · subst n
    exact solve18 h (p18 rfl).1 (p18 rfl).2 diff i j lo lt (by omega)
  by_cases hn19 : n = 19
  · subst n
    exact ten19 h g i j lo lt (by omega)
  by_cases hn20 : n = 20
  · subst n
    exact ten20 h g i j lo lt (by omega)
  by_cases hn21 : n = 21
  · subst n
    exact ten21 h g i j lo lt (by omega)
  by_cases hn22 : n = 22
  · subst n
    exact ten22 h i j lo lt (by omega)
  by_cases hn23 : n = 23
  · subst n
    exact ten23 h i j lo lt (by omega)
  by_cases hn24 : n = 24
  · subst n
    exact ten24 h i j lo lt (by omega)
  by_cases hn25 : n = 25
  · subst n
    exact ten25 h i j lo lt (by omega)
  by_cases hn26 : n = 26
  · subst n
    exact ten26 h i j lo lt (by omega)
  by_cases hn27 : n = 27
  · subst n
    exact ten27 h i j lo lt (by omega)
  omega
end Fringe
#print axioms Fringe.recoverTen
