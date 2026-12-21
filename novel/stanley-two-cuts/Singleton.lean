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

/-- Counts of orders 4, 6, 7, 8 are a,b,c,r. -/
structure Eight (n : Nat) (t : Table) (a b c r : Int) : Prop where
  low : 0 ≤ t 7 8
  low6 : 0 ≤ t 6 7
  high : t 7 8 ≤ r
  high7 : t 7 8 ≤ c
  high6 : t 6 7 ≤ c
  many : t 6 7 ≤ b
  outside : 7*(c - t 7 8) + 8*r ≤ (n : Int) - 1
  chain : t 6 8 + t 7 8 ≤ r + t 6 7
  overlap : t 4 6 + t 4 8 - t 6 8 ≤ a
  union : 4*(a - t 4 6 - t 4 8) + 6*(b - t 6 8) + 8*r ≤ (n : Int) - 1

theorem positive17 {t u : Table} {a b c r : Int}
    (ht : Eight 17 t a b c r) (hu : Eight 17 u a b c r)
    (k : Int) (pos : 0 < k) (p : t 7 8 - u 7 8 = k)
    (q : t 6 7 - u 6 7 = -k) (s : t 6 8 - u 6 8 = 0)
    (w : t 4 6 - u 4 6 = k) (v : t 4 8 - u 4 8 = 0) : False := by
  have h₁ : 7*(c - u 7 8) + 8*r ≤ 16 := hu.outside
  have h₂ : 4*(a - u 4 6 - u 4 8) + 6*(b - u 6 8) + 8*r ≤ 16 := hu.union
  have h₃ := ht.high
  have h₄ := ht.high7
  have h₅ := hu.low
  have hr : r = 1 := by omega
  have hc : c = 1 := by omega
  have h₆ := hu.high6
  have h₇ := ht.low6
  have h₈ := hu.many
  have h₉ := ht.chain
  have h₁₀ := ht.overlap
  have hs : u 6 8 ≤ 0 := by omega
  omega

theorem positive18 {t u : Table} {a b c r : Int}
    (ht : Eight 18 t a b c r) (hu : Eight 18 u a b c r)
    (k : Int) (pos : 0 < k) (p : t 7 8 - u 7 8 = k)
    (q : t 6 7 - u 6 7 = -2*k) : False := by
  have h₁ : 7*(c - u 7 8) + 8*r ≤ 17 := hu.outside
  have h₃ := ht.high
  have h₄ := ht.high7
  have h₅ := hu.low
  have hr : r = 1 := by omega
  have hc : c = 1 := by omega
  have h₆ := hu.high6
  have h₇ := ht.low6
  omega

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
theorem solve17 {d : Table} (h : Kernel 17 8 d)
    {t u : Table} {a b c r : Int} (ht : Eight 17 t a b c r) (hu : Eight 17 u a b c r)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 8) : d i j = 0 := by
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
  have e18 := h.rim 1 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e18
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
  have e27 := h.rim 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.rim 3 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e37 := h.rim 3 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e37
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.rim 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e46 := h.rim 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.rim 5 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have e56 := h.rim 5 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e56
  have kill : d 7 8 = 0 := by
    have p := diff 7 8 (by decide)
    have q := diff 6 7 (by decide)
    have hq : d 6 7 = -d 7 8 := by omega
    have w68 := diff 6 8 (by decide)
    have z68 : d 6 8 = 0 := by omega
    have w46 := diff 4 6 (by decide)
    have z46 : d 4 6 = d 7 8 := by omega
    have w48 := diff 4 8 (by decide)
    have z48 : d 4 8 = 0 := by omega
    by_cases pos : 0 < d 7 8
    · exact False.elim (positive17 ht hu (d 7 8) pos (by omega) (by omega) (by omega) (by omega) (by omega))
    by_cases neg : d 7 8 < 0
    · exact False.elim (positive17 hu ht (-d 7 8) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve18 {d : Table} (h : Kernel 18 8 d)
    {t u : Table} {a b c r : Int} (ht : Eight 18 t a b c r) (hu : Eight 18 u a b c r)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 8) : d i j = 0 := by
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
  have e18 := h.rim 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 9 (by decide), h.absent 1 9 (by decide)] at e18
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
  have e27 := h.rim 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 2 9 (by decide), h.absent 7 9 (by decide)] at e27
  have e28 := h.rim 2 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e28
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.rim 3 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 9 (by decide), h.absent 6 9 (by decide)] at e36
  have e37 := h.rim 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.rim 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 9 (by decide), h.absent 5 9 (by decide)] at e45
  have e46 := h.rim 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e47 := h.rim 4 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e47
  have e55 := h.rim 5 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e55
  have e56 := h.rim 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have kill : d 7 8 = 0 := by
    have p := diff 7 8 (by decide)
    have q := diff 6 7 (by decide)
    have hq : d 6 7 = -2*d 7 8 := by omega
    by_cases pos : 0 < d 7 8
    · exact False.elim (positive18 ht hu (d 7 8) pos (by omega) (by omega))
    by_cases neg : d 7 8 < 0
    · exact False.elim (positive18 hu ht (-d 7 8) (by omega) (by omega) (by omega))
    omega
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve19 {d : Table} (h : Kernel 19 8 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 8) : d i j = 0 := by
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
  simp only [Nat.reduceAdd, h.absent 8 9 (by decide), h.absent 1 9 (by decide)] at e18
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
  simp only [Nat.reduceAdd, h.absent 2 9 (by decide), h.absent 7 9 (by decide)] at e27
  have e28 := h.rim 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 9 (by decide), h.absent 2 9 (by decide)] at e28
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 9 (by decide), h.absent 6 9 (by decide)] at e36
  have e37 := h.rim 3 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 9 (by decide), h.absent 7 9 (by decide)] at e37
  have e38 := h.rim 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e38
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 9 (by decide), h.absent 5 9 (by decide)] at e45
  have e46 := h.rim 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 9 (by decide), h.absent 6 9 (by decide)] at e46
  have e47 := h.rim 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e55 := h.rim 5 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 9 (by decide), h.diag] at e55
  have e56 := h.rim 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e57 := h.rim 5 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e57
  have e66 := h.rim 6 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve20 {d : Table} (h : Kernel 20 8 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 8) : d i j = 0 := by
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
  simp only [Nat.reduceAdd, h.absent 8 9 (by decide), h.absent 1 9 (by decide)] at e18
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
  simp only [Nat.reduceAdd, h.absent 2 9 (by decide), h.absent 7 9 (by decide)] at e27
  have e28 := h.rim 2 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 10 (by decide), h.absent 2 10 (by decide)] at e28
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 9 (by decide), h.absent 6 9 (by decide)] at e36
  have e37 := h.rim 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 3 10 (by decide), h.absent 7 10 (by decide)] at e37
  have e38 := h.rim 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 9 (by decide), h.absent 3 9 (by decide)] at e38
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 9 (by decide), h.absent 5 9 (by decide)] at e45
  have e46 := h.rim 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 10 (by decide), h.absent 6 10 (by decide)] at e46
  have e47 := h.rim 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 9 (by decide), h.absent 7 9 (by decide)] at e47
  have e48 := h.rim 4 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e48
  have e55 := h.rim 5 5 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 10 (by decide), h.diag] at e55
  have e56 := h.rim 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 9 (by decide), h.absent 6 9 (by decide)] at e56
  have e57 := h.rim 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e66 := h.rim 6 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e66
  have e67 := h.rim 6 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e67
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
theorem solve21 {d : Table} (h : Kernel 21 8 d)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ 8) : d i j = 0 := by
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
  simp only [Nat.reduceAdd, h.absent 8 9 (by decide), h.absent 1 9 (by decide)] at e18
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
  simp only [Nat.reduceAdd, h.absent 2 9 (by decide), h.absent 7 9 (by decide)] at e27
  have e28 := h.split 2 8 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 8 10 (by decide), h.absent 2 10 (by decide)] at e28
  have e33 := h.split 3 3 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e33
  have e34 := h.split 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e34
  have e35 := h.split 3 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at e35
  have e36 := h.split 3 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 9 (by decide), h.absent 6 9 (by decide)] at e36
  have e37 := h.split 3 7 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 3 10 (by decide), h.absent 7 10 (by decide)] at e37
  have e38 := h.rim 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 10 (by decide), h.absent 3 10 (by decide)] at e38
  have e44 := h.split 4 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.diag] at e44
  have e45 := h.split 4 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 9 (by decide), h.absent 5 9 (by decide)] at e45
  have e46 := h.split 4 6 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 4 10 (by decide), h.absent 6 10 (by decide)] at e46
  have e47 := h.rim 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 4 10 (by decide), h.absent 7 10 (by decide)] at e47
  have e48 := h.rim 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 8 9 (by decide), h.absent 4 9 (by decide)] at e48
  have e55 := h.split 5 5 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd, h.absent 5 10 (by decide), h.diag] at e55
  have e56 := h.rim 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 10 (by decide), h.absent 6 10 (by decide)] at e56
  have e57 := h.rim 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 5 9 (by decide), h.absent 7 9 (by decide)] at e57
  have e58 := h.rim 5 8 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e58
  have e66 := h.rim 6 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.absent 6 9 (by decide), h.diag] at e66
  have e67 := h.rim 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have e77 := h.rim 7 7 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [h.diag] at e77
  have z12 : d 1 2 = 0 := by omega
  have z13 : d 1 3 = 0 := by omega
  have z14 : d 1 4 = 0 := by omega
  have z15 : d 1 5 = 0 := by omega
  have z16 : d 1 6 = 0 := by omega
  have z17 : d 1 7 = 0 := by omega
  have z18 : d 1 8 = 0 := by omega
  have z23 : d 2 3 = 0 := by omega
  have z24 : d 2 4 = 0 := by omega
  have z25 : d 2 5 = 0 := by omega
  have z26 : d 2 6 = 0 := by omega
  have z27 : d 2 7 = 0 := by omega
  have z28 : d 2 8 = 0 := by omega
  have z34 : d 3 4 = 0 := by omega
  have z35 : d 3 5 = 0 := by omega
  have z36 : d 3 6 = 0 := by omega
  have z37 : d 3 7 = 0 := by omega
  have z38 : d 3 8 = 0 := by omega
  have z45 : d 4 5 = 0 := by omega
  have z46 : d 4 6 = 0 := by omega
  have z47 : d 4 7 = 0 := by omega
  have z48 : d 4 8 = 0 := by omega
  have z56 : d 5 6 = 0 := by omega
  have z57 : d 5 7 = 0 := by omega
  have z58 : d 5 8 = 0 := by omega
  have z67 : d 6 7 = 0 := by omega
  have z68 : d 6 8 = 0 := by omega
  have z78 : d 7 8 = 0 := by omega
  have ivals : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have jvals : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases ivals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases jvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption | contradiction | omega
/-- With branch bound eight, distinct orders can only sum to at most 21. -/
theorem tail {n : Nat} {d : Table} (h : Kernel n 8 d) (hn : 22 ≤ n)
    (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 8) : d a b = 0 := by
  suffices step : ∀ k i j, 9 ≤ j + k → 1 ≤ i → i < j → d i j = 0 by
    exact step 9 a b (by omega) ha hab
  intro k
  induction k with
  | zero =>
    intro i j hk _ _
    exact h.absent i j (by omega)
  | succ k ih =>
    intro i j hk hi ij
    by_cases top : 8 < j
    · exact h.absent i j top
    by_cases s : 2*(i+j) < n
    · have e := h.split i j hi (by omega) s
      rw [ih i (i+j) (by omega) hi (by omega), ih j (i+j) (by omega) (by omega) (by omega)] at e
      omega
    let c := n-i-j
    have eq : i+j+c = n := by unfold c; omega
    by_cases big : 8 < c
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

theorem recover {n : Nat} {d t u : Table} {m r : Int}
    (h : Kernel n (min 8 ((n-1)/2)) d)
    (diff : ∀ i j, i < j → d i j = t i j - u i j)
    (pack : n = 15 → Packing t m r ∧ Packing u m r)
    {a b c : Int}
    (p17 : n = 17 → Eight 17 t a b c r ∧ Eight 17 u a b c r)
    (p18 : n = 18 → Eight 18 t a b c r ∧ Eight 18 u a b c r)
    (i j : Nat) (lo : 1 ≤ i) (lt : i < j) : t i j = u i j := by
  suffices d i j = 0 by rw [diff i j lt] at this; omega
  by_cases big : min 8 ((n-1)/2) < j
  · exact h.absent i j big
  by_cases high : 22 ≤ n
  · rw [show min 8 ((n-1)/2) = 8 by omega] at h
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
    exact solve17 h (p17 rfl).1 (p17 rfl).2 diff i j lo lt (by omega)
  by_cases hn18 : n = 18
  · subst n
    exact solve18 h (p18 rfl).1 (p18 rfl).2 diff i j lo lt (by omega)
  by_cases hn19 : n = 19
  · subst n
    exact solve19 h i j lo lt (by omega)
  by_cases hn20 : n = 20
  · subst n
    exact solve20 h i j lo lt (by omega)
  by_cases hn21 : n = 21
  · subst n
    exact solve21 h i j lo lt (by omega)
  omega
end Fringe
#print axioms Fringe.capacity
#print axioms Fringe.recover
