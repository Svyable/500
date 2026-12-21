import Init

namespace Fringe
set_option maxHeartbeats 6000000
abbrev Table := Nat → Nat → Int

/-- Occupancy inequalities at orders 5, 6, 7 in a 15-vertex tree.
The two counts m and r are fixed by the one-edge deck. -/
structure Packing (t : Table) (m r : Int) : Prop where
  nonneg : 0 ≤ t 5 6
  count_nonneg : 0 ≤ r
  inside : t 6 7 ≤ r
  outside : 5 * (m - t 5 7) + 7 * r ≤ 14
  overlap : t 5 6 + t 5 7 - t 6 7 ≤ m

/-- If a difference follows the exceptional direction, packing kills it. -/
theorem capacity {t u : Table} {m r : Int} (ht : Packing t m r) (hu : Packing u m r)
    (k : Int) (a : t 5 6 - u 5 6 = -k) (b : t 5 7 - u 5 7 = -k)
    (c : t 6 7 - u 6 7 = k) : k = 0 := by
  cases ht
  cases hu
  omega

def col (d : Table) (b : Nat) : Nat → Int
  | 0 => 0
  | i+1 => col d b i + d (i+1) b

/-- d records differences in strict nesting counts, including leaves.
Only the upper triangle is used. B is an upper bound on fringe order. -/
structure Kernel (n B : Nat) (d : Table) : Prop where
  absent : ∀ i j, B < j → d i j = 0
  diag : ∀ i, d i i = 0
  mass : ∀ j, col d j (j-1) = 0
  split : ∀ a b, 1 ≤ a → a ≤ b → 2*(a+b) < n →
    d a (a+b) + d b (a+b) = d a b
  rim : ∀ a b c, 1 ≤ a → a ≤ b → b ≤ c → 2*c ≤ n → a+b+c = n →
    d a b + d a c + d b c = 0

theorem solve5 {d : Table} (h : Kernel 5 2 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 2) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.rim 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e12
  have z12 : d 1 2 = 0 := by omega
  have ivals : i = 1 := by omega
  have jvals : j = 2 := by omega
  rcases ivals with rfl
  all_goals rcases jvals with rfl
  all_goals first | assumption | contradiction | omega
theorem solve6 {d : Table} (h : Kernel 6 2 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 2) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.rim 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 3 (by decide), h.absent 2 3 (by decide)] at e12
  have z12 : d 1 2 = 0 := by omega
  have ivals : i = 1 := by omega
  have jvals : j = 2 := by omega
  rcases ivals with rfl
  all_goals rcases jvals with rfl
  all_goals first | assumption | contradiction | omega
theorem solve7 {d : Table} (h : Kernel 7 3 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 3) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.rim 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e13
  have e22 := h.rim 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e22
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 := by omega
  have jvals : j = 2 ∨ j = 3 := by omega
  rcases ivals with rfl | rfl
  all_goals rcases jvals with rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve8 {d : Table} (h : Kernel 8 3 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 3) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.rim 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 4 (by decide), h.absent 3 4 (by decide)] at e13
  have e22 := h.rim 2 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 4 (by decide), h.diag] at e22
  have e23 := h.rim 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e23
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 := by omega
  have jvals : j = 2 ∨ j = 3 := by omega
  rcases ivals with rfl | rfl
  all_goals rcases jvals with rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve9 {d : Table} (h : Kernel 9 4 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 4) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.rim 1 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e14
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.rim 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.rim 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e33
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ivals with rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve10 {d : Table} (h : Kernel 10 4 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 4) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.rim 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 5 (by decide), h.absent 4 5 (by decide)] at e14
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.rim 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 5 (by decide), h.absent 3 5 (by decide)] at e23
  have e24 := h.rim 2 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e24
  have e33 := h.rim 3 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e33
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ivals with rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve11 {d : Table} (h : Kernel 11 5 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 5) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.rim 1 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e15
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.rim 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.rim 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e33
  have e34 := h.rim 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e34
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases ivals with rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve12 {d : Table} (h : Kernel 12 5 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 5) : d i j = 0 := by
  have m2 := h.mass 2
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m2
  have m3 := h.mass 3
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m3
  have m4 := h.mass 4
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m4
  have m5 := h.mass 5
  simp only [Nat.reduceSub, col, Nat.reduceAdd, Int.zero_add] at m5
  have e11 := h.split 1 1 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e11
  have e12 := h.split 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e12
  have e13 := h.split 1 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e13
  have e14 := h.split 1 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e14
  have e15 := h.rim 1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 6 (by decide), h.absent 5 6 (by decide)] at e15
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.rim 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 6 (by decide), h.absent 4 6 (by decide)] at e24
  have e25 := h.rim 2 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e25
  have e33 := h.rim 3 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 6 (by decide), h.diag] at e33
  have e34 := h.rim 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.rim 4 4 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e44
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases ivals with rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve13 {d : Table} (h : Kernel 13 6 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 6) : d i j = 0 := by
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
  have e16 := h.rim 1 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e16
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.rim 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.rim 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e35 := h.rim 3 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e35
  have e44 := h.rim 4 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e44
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve14 {d : Table} (h : Kernel 14 6 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 6) : d i j = 0 := by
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
  have e16 := h.rim 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 7 (by decide), h.absent 6 7 (by decide)] at e16
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.rim 2 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 7 (by decide), h.absent 5 7 (by decide)] at e25
  have e26 := h.rim 2 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e26
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.rim 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 7 (by decide), h.absent 4 7 (by decide)] at e34
  have e35 := h.rim 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.rim 4 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e44
  have e45 := h.rim 4 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e45
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve15 {d : Table} (h : Kernel 15 7 d)
    {t u : Table} {m r : Int} (ht : Packing t m r) (hu : Packing u m r)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 7) : d i j = 0 := by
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
  have e17 := h.rim 1 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e17
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.rim 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.rim 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e36 := h.rim 3 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e36
  have e44 := h.rim 4 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e44
  have e45 := h.rim 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.rim 5 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have kill : d 6 7 = 0 := by
    apply capacity ht hu
    · rw [← diff 5 6 (by decide)]
      omega
    · rw [← diff 5 7 (by decide)]
      omega
    · exact (diff 6 7 (by decide)).symm
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve16 {d : Table} (h : Kernel 16 7 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 7) : d i j = 0 := by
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
  have e17 := h.rim 1 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 1 8 (by decide), h.absent 7 8 (by decide)] at e17
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.rim 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 8 (by decide), h.absent 6 8 (by decide)] at e26
  have e27 := h.rim 2 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e27
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.rim 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 8 (by decide), h.absent 5 8 (by decide)] at e35
  have e36 := h.rim 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.rim 4 4 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 8 (by decide), h.diag] at e44
  have e45 := h.rim 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e46 := h.rim 4 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e46
  have e55 := h.rim 5 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve17 {d : Table} (h : Kernel 17 7 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 7) : d i j = 0 := by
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
  simp only [Nat.reduceAdd, h.absent 1 8 (by decide), h.absent 7 8 (by decide)] at e17
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 2 8 (by decide), h.absent 6 8 (by decide)] at e26
  have e27 := h.rim 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 8 (by decide), h.absent 7 8 (by decide)] at e27
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 8 (by decide), h.absent 5 8 (by decide)] at e35
  have e36 := h.rim 3 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 8 (by decide), h.absent 6 8 (by decide)] at e36
  have e37 := h.rim 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e37
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 8 (by decide), h.diag] at e44
  have e45 := h.rim 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 8 (by decide), h.absent 5 8 (by decide)] at e45
  have e46 := h.rim 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.rim 5 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have e56 := h.rim 5 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e56
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve18 {d : Table} (h : Kernel 18 7 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 7) : d i j = 0 := by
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
  simp only [Nat.reduceAdd, h.absent 1 8 (by decide), h.absent 7 8 (by decide)] at e17
  have e22 := h.split 2 2 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e22
  have e23 := h.split 2 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e23
  have e24 := h.split 2 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e24
  have e25 := h.split 2 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e25
  have e26 := h.split 2 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 2 8 (by decide), h.absent 6 8 (by decide)] at e26
  have e27 := h.rim 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 9 (by decide), h.absent 7 9 (by decide)] at e27
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 8 (by decide), h.absent 5 8 (by decide)] at e35
  have e36 := h.rim 3 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 9 (by decide), h.absent 6 9 (by decide)] at e36
  have e37 := h.rim 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 8 (by decide), h.absent 7 8 (by decide)] at e37
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 8 (by decide), h.diag] at e44
  have e45 := h.rim 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 9 (by decide), h.absent 5 9 (by decide)] at e45
  have e46 := h.rim 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 8 (by decide), h.absent 6 8 (by decide)] at e46
  have e47 := h.rim 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e47
  have e55 := h.rim 5 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 8 (by decide), h.diag] at e55
  have e56 := h.rim 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
/-- With branch bound seven, distinct orders can only sum to at most 18. -/
theorem tail {n : Nat} {d : Table} (h : Kernel n 7 d) (hn : 19 ≤ n)
    (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 7) : d a b = 0 := by
  suffices step : ∀ k i j, 8 ≤ j + k → 1 ≤ i → i < j → d i j = 0 by
    exact step 8 a b (by omega) ha hab
  intro k
  induction k with
  | zero =>
    intro i j hk _ _
    exact h.absent i j (by omega)
  | succ k ih =>
    intro i j hk hi ij
    by_cases top : 7 < j
    · exact h.absent i j top
    by_cases s : 2*(i+j) < n
    · have e := h.split i j hi (by omega) s
      rw [ih i (i+j) (by omega) hi (by omega), ih j (i+j) (by omega) (by omega) (by omega)] at e
      omega
    let c := n-i-j
    have eq : i+j+c = n := by unfold c; omega
    by_cases big : 7 < c
    · have e := h.rim i j c hi (by omega) (by omega) (by omega) eq
      rw [h.absent i c big, h.absent j c big] at e
      omega
    by_cases ic : i = c
    · subst i
      have e := h.rim c c j hi (by omega) (by omega) (by omega) (by omega)
      rw [h.diag] at e
      omega
    have jc : j = c := by omega
    rw [← jc] at eq
    have e := h.rim i j j hi (by omega) (by omega) (by omega) eq
    rw [h.diag] at e
    omega

theorem recover {n : Nat} {d t u : Table} {m r : Int}
    (h : Kernel n (min 7 ((n-1)/2)) d)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (pack : n = 15 → Packing t m r ∧ Packing u m r)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) : t i j = u i j := by
  suffices d i j = 0 by rw [diff i j lt] at this; omega
  by_cases big : min 7 ((n-1)/2) < j
  · exact h.absent i j big
  by_cases high : 19 ≤ n
  · rw [show min 7 ((n-1)/2) = 7 by omega] at h
    exact tail h high i j lo lt (by omega)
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
    exact solve17 h i j lo lt (by omega)
  by_cases hn18 : n = 18
  · subst n
    exact solve18 h i j lo lt (by omega)
  omega
end Fringe
#print axioms Fringe.capacity
#print axioms Fringe.recover
