import Std

/-! Enumeration of product spaces and finite injections without a dependency on Mathlib. -/
namespace Warning.Roster

structure Enum (α : Type) (n : Nat) where
  rows : List α
  size : rows.length = n
  unique : rows.Nodup
  full : ∀ a, a ∈ rows

variable {α β γ : Type} {n m : Nat}

def digits (n : Nat) : Enum (Fin n) n :=
  ⟨List.finRange n, List.length_finRange, List.nodup_finRange _, List.mem_finRange⟩

private theorem constSum (s : List α) (m : Nat) :
    (s.map (fun _ => m)).sum = s.length * m := by
  induction s with
  | nil => simp
  | cons a t ih => simp [ih,Nat.succ_mul,Nat.add_comm]

def combine (a : Enum α n) (b : Enum β m) (f : α → β → γ)
    (inj : ∀ x y u v, f x y = f u v → x = u ∧ y = v)
    (all : ∀ z, ∃ x y, f x y = z) : Enum γ (n*m) where
  rows := a.rows.flatMap fun x => b.rows.map (f x)
  size := by simp only [List.length_flatMap, List.length_map, b.size, constSum, a.size]
  unique := by
    unfold List.Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {y v} ne h => ne (inj x y x v h).2) b.unique
    · refine List.Pairwise.imp ?_ a.unique
      intro x u ne y hy v hv
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
      exact fun h => ne (inj x p u q h).1
  full := by
    intro z
    obtain ⟨x,y,rfl⟩ := all z
    exact List.mem_flatMap.mpr ⟨x,a.full x,List.mem_map.mpr ⟨y,b.full y,rfl⟩⟩

def prod (a : Enum α n) (b : Enum β m) : Enum (α × β) (n*m) :=
  combine a b Prod.mk (fun _ _ _ _ h => Prod.mk.inj h) (fun z => ⟨z.1,z.2,rfl⟩)

def words (a : Enum α n) : (k : Nat) → Enum (Fin k → α) (n^k)
  | 0 => ⟨[fun i => Fin.elim0 i],rfl,by simp,fun x => by
      simp only [List.mem_singleton]
      exact funext (fun i => Fin.elim0 i)⟩
  | k+1 => by
    rw [Nat.pow_succ,Nat.mul_comm]
    apply combine a (words a k) (fun x y => Fin.cases (motive := fun _ => α) x y)
    · intro x y u v h
      exact ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩
    · intro z
      exact ⟨z 0,fun i => z i.succ,funext (fun i => by cases i using Fin.cases <;> rfl)⟩

theorem embed (a : Enum α n) (b : List β) (nd : b.Nodup) (h : n ≤ b.length) :
    ∃ f : α → β, Function.Injective f ∧ ∀ x, f x ∈ b := by
  classical
  have ha (x : α) : a.rows.idxOf x < a.rows.length := List.idxOf_lt_length_iff.mpr (a.full x)
  have hb (x : α) : a.rows.idxOf x < b.length :=
    Nat.lt_of_lt_of_le (ha x) (by rw [a.size]; exact h)
  refine ⟨fun x => b[a.rows.idxOf x]'(hb x),?_,fun x => List.getElem_mem (hb x)⟩
  intro x y e
  have eq := (List.Nodup.getElem_inj nd).mp e
  calc
    x = a.rows[a.rows.idxOf x]'(ha x) := (List.getElem_idxOf (ha x)).symm
    _ = a.rows[a.rows.idxOf y]'(ha y) := (List.Nodup.getElem_inj a.unique).mpr eq
    _ = y := List.getElem_idxOf (ha y)

/-- Pull back a full enumeration along an injection. -/
theorem roster (a : Enum α n) (f : β → α) (inj : Function.Injective f) :
    ∃ l : List β, l.Nodup ∧ ∀ x, x ∈ l := by
  classical
  have aux (r : List α) (nd : r.Nodup) :
      ∃ l : List β, l.Nodup ∧ ∀ x, x ∈ l ↔ f x ∈ r := by
    induction r with
    | nil => exact ⟨[],by simp⟩
    | cons y t ih =>
      obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
      obtain ⟨l,nl,h⟩ := ih nt
      by_cases hl : ∃ x, f x = y
      · obtain ⟨x,rfl⟩ := hl
        refine ⟨x::l,List.nodup_cons.mpr ⟨fun hx => fresh ((h x).mp hx),nl⟩,?_⟩
        intro z
        simp only [List.mem_cons,h]
        exact or_congr ⟨congrArg f,fun h => inj h⟩ Iff.rfl
      · exact ⟨l,nl,fun x => by
          have ne : f x ≠ y := fun e => hl ⟨x,e⟩
          simp [h,ne]⟩
  obtain ⟨l,nd,h⟩ := aux a.rows a.unique
  exact ⟨l,nd,fun x => (h x).mpr (a.full _)⟩

end Warning.Roster
