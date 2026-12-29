/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Nonbacktracking collision count: numeric endpoint multiset, monotonicity under
edge addition, and exact 13-duplicate necessary condition under full coverage.
Graph-level cubic enumeration and coverage are separate obligations. -/
module
public import C9Loss4Model
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def duplicateCount {α : Type} [DecidableEq α] : List α → Nat
  | [] => 0
  | x::xs => (if x∈xs then 1 else 0)+duplicateCount xs

theorem duplicateCount_mono {α : Type} [DecidableEq α] {xs ys : List α}
    (h : List.Sublist xs ys) : duplicateCount xs≤duplicateCount ys := by
  induction h with
  | slnil => simp [duplicateCount]
  | @cons s t a h ih =>
    by_cases ha : a∈t <;> simp only [duplicateCount,ha,ite_true,ite_false] <;> omega
  | @cons_cons s t a h ih =>
    by_cases hs : a∈s
    · have ht : a∈t := h.subset hs
      simp only [duplicateCount,hs,ht,ite_true]
      omega
    · by_cases ht : a∈t <;> simp only [duplicateCount,hs,ht,ite_true,ite_false] <;> omega

/-- Retain the final occurrence of each endpoint label. -/
def distinctEnds {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x∈xs then distinctEnds xs else x::distinctEnds xs

theorem mem_distinctEnds {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    x∈distinctEnds xs ↔ x∈xs := by
  induction xs with
  | nil => simp [distinctEnds]
  | cons a t ih =>
    by_cases ha : a∈t
    · simp only [distinctEnds,ha,ite_true,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|h)
        · exact ha
        · exact h
    · simp [distinctEnds,ha,ih]

theorem distinctEnds_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (distinctEnds xs).Nodup := by
  induction xs with
  | nil => simp [distinctEnds]
  | cons a t ih =>
    by_cases ha : a∈t
    · simpa [distinctEnds,ha] using ih
    · simp [distinctEnds,ha,mem_distinctEnds,ih]

theorem duplicateCount_length {α : Type} [DecidableEq α] (xs : List α) :
    duplicateCount xs+(distinctEnds xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a∈t <;> simp only [duplicateCount,distinctEnds,ha,ite_true,ite_false,List.length_cons] <;> omega

private theorem filter_mono {α : Type} (p q : α→Bool)
    (h : ∀ a,p a=true→q a=true) (xs : List α) :
    List.Sublist (xs.filter p) (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons a t ih =>
    cases hp : p a
    · cases hq : q a
      · simpa [List.filter,hp,hq] using ih
      · simpa [List.filter,hp,hq] using ih.cons a
    · have hq := h a hp
      simpa [List.filter,hp,hq] using ih.cons_cons a

private theorem flatmap_mono {α β : Type} {xs ys : List α} (f g : α→List β)
    (h : List.Sublist xs ys) (hf : ∀ u,List.Sublist (f u) (g u)) :
    List.Sublist (xs.flatMap f) (ys.flatMap g) := by
  induction h with
  | slnil => exact .slnil
  | @cons s t a h ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right (g a) (t.flatMap g))
  | @cons_cons s t a h ih =>
    simp only [List.flatMap_cons]
    exact (hf a).append ih

def canonEdge (u v : Nat) : Edge := (min u v,max u v)

def adjacency (g : Graph) (u v : Nat) : Bool := (g.getD u 0).testBit v

def nexts (a : Nat→Nat→Bool) (u v : Nat) : List Nat :=
  (List.range 32).filter fun w => a v w && w != u

/-- Every nonempty extension of length at most k, retaining multiplicities. -/
def ends (a : Nat→Nat→Bool) (u v : Nat) : Nat→List Edge
  | 0 => []
  | k+1 => (nexts a u v).flatMap fun w => canonEdge v w::ends a v w k

def rootedEnds (a : Nat→Nat→Bool) (e : Edge) : List Edge :=
  canonEdge e.1 e.2 :: (ends a e.1 e.2 4 ++ ends a e.2 e.1 4)

def edgeCollision (g : Graph) (e : Edge) : Bool :=
  decide (13<duplicateCount (rootedEnds (adjacency g) e))

def bad (g : Graph) (roots : List Edge) : Bool :=
  roots.any (edgeCollision g)

theorem ends_mono {a b : Nat→Nat→Bool}
    (h : ∀ u v,a u v=true→b u v=true) (u v k : Nat) :
    List.Sublist (ends a u v k) (ends b u v k) := by
  induction k generalizing u v with
  | zero => exact .slnil
  | succ k ih =>
    simp only [ends]
    apply flatmap_mono
    · unfold nexts
      apply filter_mono
      intro w hw
      simp only [Bool.and_eq_true] at hw ⊢
      exact ⟨h v w hw.1,hw.2⟩
    · intro w
      exact (ih v w).cons_cons _

theorem rootedEnds_mono {a b : Nat→Nat→Bool}
    (h : ∀ u v,a u v=true→b u v=true) (e : Edge) :
    List.Sublist (rootedEnds a e) (rootedEnds b e) :=
  ((ends_mono h e.1 e.2 4).append (ends_mono h e.2 e.1 4)).cons_cons _

private theorem flatmap_length_bound {α β : Type} (f : α→List β)
    (xs : List α) (c : Nat) (h : ∀ x∈xs,(f x).length≤c) :
    (xs.flatMap f).length≤xs.length*c := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def cap : Nat→Nat
  | 0 => 0
  | k+1 => 2*(1+cap k)

theorem ends_length_le (a : Nat→Nat→Bool)
    (h : ∀ u v,a u v=true→(nexts a u v).length≤2)
    (u v k : Nat) (hu : a u v=true) : (ends a u v k).length≤cap k := by
  induction k generalizing u v with
  | zero => simp [ends,cap]
  | succ k ih =>
    simp only [ends,cap]
    have hf : ∀ w∈nexts a u v,(canonEdge v w::ends a v w k).length≤1+cap k := by
      intro w hw
      have hw' := (List.mem_filter.mp hw).2
      simp only [Bool.and_eq_true] at hw'
      have hvw : a v w=true := hw'.1
      simp only [List.length_cons]
      have hb := ih v w hvw
      omega
    exact Nat.le_trans (flatmap_length_bound _ _ _ hf)
      (Nat.mul_le_mul_right _ (h u v hu))

theorem rootedEnds_length_le (a : Nat→Nat→Bool)
    (h : ∀ u v,a u v=true→(nexts a u v).length≤2)
    (e : Edge) (h1 : a e.1 e.2=true) (h2 : a e.2 e.1=true) :
    (rootedEnds a e).length≤61 := by
  have hL := ends_length_le a h e.1 e.2 4 h1
  have hR := ends_length_le a h e.2 e.1 4 h2
  have hc : cap 4=30 := rfl
  rw [hc] at hL hR
  simp only [rootedEnds,List.length_cons,List.length_append]
  omega

theorem end_step_mem (a : Nat→Nat→Bool) {u v w k : Nat}
    (h : w∈nexts a u v) : canonEdge v w∈ends a u v (k+1) := by
  simp only [ends,List.mem_flatMap]
  exact ⟨w,h,by simp⟩

theorem end_tail_mem (a : Nat→Nat→Bool) {u v w k : Nat} {e : Edge}
    (h : w∈nexts a u v) (he : e∈ends a v w k) :
    e∈ends a u v (k+1) := by
  simp only [ends,List.mem_flatMap]
  exact ⟨w,h,by simp [he]⟩

theorem canonEdge_comm (u v : Nat) : canonEdge u v=canonEdge v u := by
  simp [canonEdge,Nat.min_comm,Nat.max_comm]

theorem rooted_swap (a : Nat→Nat→Bool) (u v : Nat) (e : Edge) :
    e∈rootedEnds a (u,v) ↔ e∈rootedEnds a (v,u) := by
  simp only [rootedEnds,List.mem_cons,List.mem_append]
  rw [canonEdge_comm u v]
  constructor <;> intro h
  · rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

private theorem rooted_right (a : Nat→Nat→Bool) (u v : Nat) {e : Edge}
    (h : e∈ends a v u 4) : e∈rootedEnds a (u,v) := by
  simp [rootedEnds,h]

private theorem next_mem (a : Nat→Nat→Bool)
    (hb : ∀ u v,a u v=true→u<32∧v<32)
    {u v w : Nat} (h : a v w=true) (hne : w≠u) :
    w∈nexts a u v := by
  have hw := (hb v w h).2
  simp [nexts,List.mem_range,hw,h,hne]

/-- A terminal edge sharing a root endpoint. -/
theorem cover0 (a : Nat→Nat→Bool)
    (hb : ∀ u v,a u v=true→u<32∧v<32)
    (x y w : Nat) (h : a x w=true) :
    canonEdge x w∈rootedEnds a (x,y) := by
  by_cases he : w=y
  · subst w
    simp [rootedEnds]
  · exact rooted_right a x y (end_step_mem a (k:=3) (next_mem a hb h he))

/-- A one-step endpoint path; immediate backtracking at either end is
eliminated by choosing the other endpoint of that fixed edge. -/
theorem cover1 (a : Nat→Nat→Bool)
    (hb : ∀ u v,a u v=true→u<32∧v<32)
    (x y z w : Nat) (h1 : a x z=true) (h2 : a z w=true) :
    canonEdge z w∈rootedEnds a (x,y) := by
  by_cases hz : z=y
  · subst z
    exact (rooted_swap a x y _).mpr (cover0 a hb y x w h2)
  · by_cases hw : w=x
    · subst w
      rw [canonEdge_comm z x]
      exact cover0 a hb x y z h1
    · have he : canonEdge z w∈ends a x z 3 :=
        end_step_mem a (k:=2) (next_mem a hb h2 hw)
      exact rooted_right a x y (end_tail_mem a (next_mem a hb h1 hz) he)

/-- Two-step endpoint paths also permit deleting an internal backtrack. -/
theorem cover2 (a : Nat→Nat→Bool)
    (hb : ∀ u v,a u v=true→u<32∧v<32)
    (x y t z w : Nat) (h1 : a x t=true) (h2 : a t z=true) (h3 : a z w=true) :
    canonEdge z w∈rootedEnds a (x,y) := by
  by_cases ht : t=y
  · subst t
    exact (rooted_swap a x y _).mpr (cover1 a hb y x z w h2 h3)
  · by_cases hw : w=t
    · subst w
      rw [canonEdge_comm z t]
      exact cover1 a hb x y t z h1 h2
    · by_cases hz : z=x
      · subst z
        exact cover0 a hb x y w h3
      · have he : canonEdge z w∈ends a t z 2 :=
          end_step_mem a (k:=1) (next_mem a hb h3 hw)
        have hm : canonEdge z w∈ends a x t 3 :=
          end_tail_mem a (next_mem a hb h2 hz) he
        exact rooted_right a x y (end_tail_mem a (next_mem a hb h1 ht) hm)

/-- Three-step endpoint paths reduce to a short nonbacktracking extension
without any girth assumption. -/
theorem cover3 (a : Nat→Nat→Bool)
    (hb : ∀ u v,a u v=true→u<32∧v<32)
    (x y t r z w : Nat) (h1 : a x t=true) (h2 : a t r=true)
    (h3 : a r z=true) (h4 : a z w=true) :
    canonEdge z w∈rootedEnds a (x,y) := by
  by_cases ht : t=y
  · subst t
    exact (rooted_swap a x y _).mpr (cover2 a hb y x r z w h2 h3 h4)
  · by_cases hw : w=r
    · subst w
      rw [canonEdge_comm z r]
      exact cover2 a hb x y t r z h1 h2 h3
    · by_cases hr : r=x
      · subst r
        exact cover1 a hb x y z w h3 h4
      · by_cases hz : z=t
        · subst z
          exact cover1 a hb x y t w h1 h4
        · have he : canonEdge z w∈ends a r z 1 :=
            end_step_mem a (k:=0) (next_mem a hb h4 hw)
          have hq : canonEdge z w∈ends a t r 2 :=
            end_tail_mem a (next_mem a hb h3 hz) he
          have hm : canonEdge z w∈ends a x t 3 :=
            end_tail_mem a (next_mem a hb h2 hr) hq
          exact rooted_right a x y (end_tail_mem a (next_mem a hb h1 ht) hm)

theorem collision_cap {g : Graph} {a : Nat→Nat→Bool} (e : Edge)
    (h : ∀ u v,adjacency g u v=true→a u v=true)
    (hlen : (rootedEnds a e).length≤61)
    (hcover : 48≤(distinctEnds (rootedEnds a e)).length) :
    edgeCollision g e=false := by
  have hm := duplicateCount_mono (rootedEnds_mono h e)
  have hc := duplicateCount_length (rootedEnds a e)
  have hn : ¬13<duplicateCount (rootedEnds (adjacency g) e) := by omega
  simp [edgeCollision,hn]

theorem bad_false_of_caps (g : Graph) (roots : List Edge)
    (h : ∀ e∈roots,edgeCollision g e=false) : bad g roots=false := by
  rw [bad,List.any_eq_false]
  intro e he
  simp [h e he]

#print axioms duplicateCount_mono
#print axioms mem_distinctEnds
#print axioms distinctEnds_nodup
#print axioms duplicateCount_length
#print axioms ends_mono
#print axioms rootedEnds_mono
#print axioms ends_length_le
#print axioms rootedEnds_length_le
#print axioms end_step_mem
#print axioms end_tail_mem
#print axioms canonEdge_comm
#print axioms rooted_swap
#print axioms cover0
#print axioms cover1
#print axioms cover2
#print axioms cover3
#print axioms collision_cap
#print axioms bad_false_of_caps
end C9Collision
