import Init
namespace Four
abbrev Seq := Nat → Nat
abbrev Price := Nat → Int
def gap (i a : Nat) := i-a+(a-i)
def w (u : Seq) (x : Nat) := gap x (u x)
def labels (n : Nat) := List.range' 1 n
def total (s : List Nat) (f : Price) := (s.map f).sum

/-- Index each vertex by its label, orient toward label zero. -/
structure Tree (n : Nat) (u : Seq) : Prop where
  zero : u 0 = 0
  bound : ∀ i ∈ labels n, u i ≤ n
  rank : ∃ r : Seq, ∀ i ∈ labels n, r (u i) < r i
  graceful : ((labels n).map (w u)).Perm (labels n)

structure Chain (n : Nat) (u : Seq) : Prop extends Tree n u where
  root : ∃ a b, ∀ i ∈ labels n, u i = 0 → i=a ∨ i=b
  thin : ∀ i ∈ labels n, ∀ j ∈ labels n, u i ≠ 0 → u i = u j → i=j

def Short (n : Nat) (u : Seq) :=
  ∀ i ∈ labels n, w u (w u i) = i ∨ w u (w u (w u i)) = i

/-- The unrestricted conjecture in parent-first coordinates.
Indices, unlike labels, are fixed before the labeling is chosen. -/
def Conjecture : Prop := ∀ (n : Nat) (p : Seq), (∀ i ∈ labels n, p i < i) →
  ∃ f : Seq, ((List.range (n+1)).map f).Perm (List.range (n+1)) ∧
    ((labels n).map fun i => gap (f i) (f (p i))).Perm (labels n)

def PathTarget : Prop := (∀ n u, Chain n u → Short n u → n ≤ 17) ∧
  ∃ u, Chain 17 u ∧ Short 17 u

def step (u : Seq) : Nat → Seq
  | 0 => id
  | j+1 => fun i => step u j (w u i)
def fast (n : Nat) (u : Seq) (k : Nat) :=
  (labels n).filter fun i => (labels k).any fun j => step u j i == i

def leaves (n : Nat) (u : Seq) := (labels n).filter fun i => !( (labels n).map u |>.contains i)

theorem mem {n x : Nat} : x ∈ labels n ↔ 0<x ∧ x≤n := by
  rw [labels,List.mem_range'_1]; omega

theorem nd (n : Nat) : (labels n).Nodup := List.nodup_range' 1

theorem Tree.next {n u} (h : Tree n u) {x} (a : x ∈ labels n) : w u x ∈ labels n :=
  h.graceful.mem_iff.mp (List.mem_map.mpr ⟨_,a,rfl⟩)

theorem sameSum {s t : List Nat} (p : s.Perm t) (f : Price) : total s f = total t f := by
  unfold total
  induction p with
  | nil => rfl
  | cons _ _ e => simp only [List.map_cons,List.sum_cons,e]
  | swap => simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ a b => exact a.trans b

theorem addSum (s : List Nat) (f g : Price) :
    total s (fun i => f i + g i) = total s f + total s g := by
  unfold total
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem mono {s : List Nat} {f g : Price} (h : ∀ x ∈ s, f x ≤ g x) : total s f ≤ total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x t ih =>
    have b := ih (fun i a => h i (by simp [a]))
    have := h x (by simp)
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem subsetSum {s t : List Nat} {f : Price} (d : s.Nodup) (sub : s ⊆ t)
    (pos : ∀ i ∈ t, 0 ≤ f i) : total s f ≤ total t f := by
  induction s generalizing t with
  | nil =>
    have a := mono (f := fun _ => 0) pos
    have z : total t (fun _ => 0) = 0 := by
      clear a pos sub
      induction t <;> simp_all [total]
    rw [z] at a
    exact a
  | cons i l ih =>
    obtain ⟨ne,nod⟩ := List.nodup_cons.mp d
    rw [sameSum (List.perm_cons_erase (sub List.mem_cons_self)) f]
    have sl : l ⊆ t.erase i := by
      intro j a
      exact (List.mem_erase_of_ne (show j ≠ i from fun e => ne (e ▸ a))).mpr
        (sub (List.mem_cons_of_mem _ a))
    have := ih nod sl (fun x a => pos x (List.mem_of_mem_erase a))
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem filtered (s : List Nat) (p : Nat → Bool) (f : Price) :
    total s f = total (s.filter p) f + total (s.filter fun i => !(p i)) f := by
  unfold total
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases e : p x <;> simp [e,ih] <;> omega

theorem constSum (s : List Nat) (k : Int) :
    total s (fun _ => k) = k * (s.length : Int) := by
  unfold total
  induction s with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,
      Int.natCast_add,Int.mul_add];simp;omega

theorem mapSum (s : List Nat) (g : Seq) (f : Price) :
    total (s.map g) f = total s (fun i => f (g i)) := by simp [total,List.map_map,Function.comp_def]

/-- The uncovered vertices may all be paid for at the cap. Every other
positive parent has unit capacity. -/
theorem budget {n : Nat} {u : Seq} (h : Tree n u) (free : List Nat)
    (nz : ∀ i ∈ labels n, i ∉ free → u i ≠ 0)
    (thin : ∀ i ∈ labels n, i ∉ free → ∀ j ∈ labels n, j ∉ free → u i = u j → i=j)
    (y : Price) (k : Int) (cap : 0 ≤ k)
    (price : ∀ i ∈ labels n, 0 ≤ y i)
    (f : Price) (pay : ∀ i ∈ labels n, i ∈ free → f i ≤ k)
    (rest : ∀ i ∈ labels n, i ∉ free → f i = y (u i)) :
    total (labels n) f ≤ total (labels n) y + k * (free.length : Int) := by
  let a := (labels n).filter fun i => decide (i ∈ free)
  let b := (labels n).filter fun i => !(decide (i ∈ free))
  have ha (x) : x ∈ a ↔ x ∈ labels n ∧ x ∈ free := by simp [a]
  have hb (x) : x ∈ b ↔ x ∈ labels n ∧ x ∉ free := by simp [b]
  have da : a.Nodup := (nd n).filter _
  have db : b.Nodup := (nd n).filter _
  have sub : a ⊆ free := fun x t => ((ha x).mp t).2
  have le := da.length_le_of_subset sub
  have pa := mono (s:=a) (f:=f) (g:=fun _ => k)
    (fun x t => pay x ((ha x).mp t).1 ((ha x).mp t).2)
  rw [constSum] at pa
  have upper := Int.le_trans pa (Int.mul_le_mul_of_nonneg_left
    (show (a.length : Int) ≤ free.length by omega) cap)
  have du : (b.map u).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ db
    intro i j s t ne eq
    exact ne (thin i ((hb i).mp s).1 ((hb i).mp s).2 j ((hb j).mp t).1 ((hb j).mp t).2 eq)
  have sb : b.map u ⊆ labels n := by
    intro i t
    obtain ⟨j,v,rfl⟩ := List.mem_map.mp t
    obtain ⟨l,r⟩ := (hb j).mp v
    exact mem.mpr ⟨Nat.pos_of_ne_zero (nz _ l r),h.bound _ l⟩
  have pb := subsetSum du sb price
  rw [mapSum] at pb
  have lower := Int.le_trans (mono (s:=b) (f:=f) (g:=fun i => y (u i))
    (fun x t => Int.le_of_eq (rest x ((hb x).mp t).1 ((hb x).mp t).2))) pb
  rw [filtered _ (fun i => decide (i ∈ free)) f]
  change total a f + total b f ≤ _
  omega
end Four
