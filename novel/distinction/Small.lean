import Dimension
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Lean.Grind
attribute [local instance] Semiring.natCast
namespace Small

-- Six bits in the order AB AC AD BC BD CD.
def sig (a b c d e f : Bool) :=
  let A := a.toNat+b.toNat+c.toNat
  let B := a.toNat+d.toNat+e.toNat
  let C := b.toNat+d.toNat+f.toNat
  let D := c.toNat+e.toNat+f.toNat
  let tag := fun (x : Bool) (i j : Nat) => (x, min i j, max i j)
  [tag a A B, tag b A C, tag c A D, tag d B C, tag e B D, tag f C D]

abbrev Tags := List (Bool × Nat × Nat)
def fits (g : Tags) (l : List Nat) : Bool :=
  (List.range 6).all fun i => (List.range i).all fun j =>
    g[i]? != g[j]? || l[i]? == l[j]?

def layouts : List (List Nat) :=
  [[4,4,4,12,12,12],[4,12,12,4,4,12],[12,4,12,4,12,4],[12,12,4,12,4,4],
   [8,4,4,4,4,8],[4,8,4,4,8,4],[4,4,8,8,4,4]]

theorem classify : ∀ a b c d e f : Bool,
    ¬ (a = b ∧ a = c ∧ a = d ∧ a = e ∧ a = f) →
    layouts.any (fits (sig a b c d e f)) = true := by decide +kernel

theorem sound (g : Tags) (l : List Nat) (h : fits g l = true)
    (i j : Nat) (hi : i < 6) (hj : j < 6) (eq : g[i]? = g[j]?) :
    l[i]? = l[j]? := by
  simp only [fits,List.all_eq_true,List.mem_range,bne_iff_ne, Bool.or_eq_true,
    beq_iff_eq] at h
  by_cases lt : j < i
  · exact (h i hi j lt).resolve_left (fun ne => ne eq)
  by_cases gt : i < j
  · exact ((h j hj i gt).resolve_left (fun ne => ne eq.symm)).symm
  rw [show i = j by omega]

open Dimension
variable {K : Type} [Field K]

def table (a b c d : P K) := [q a b,q a c,q a d,q b c,q b d,q c d]

theorem realize (s : K) (hs : s*s=3) (l : List Nat) (hl : l ∈ layouts) :
    ∃ a b c d : P K, table a b c d = l.map NatCast.natCast := by
  simp only [layouts,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with h|h|h|h|h|h|h <;> subst l
  · refine ⟨(0,0),(2,0),(-1,s),(-1,-s),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(2,0),(0,0),(-1,s),(-1,-s),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(2,0),(-1,s),(0,0),(-1,-s),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(2,0),(-1,s),(-1,-s),(0,0),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(1,1),(-1,-1),(1,-1),(-1,1),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(1,1),(1,-1),(-1,-1),(-1,1),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind
  · refine ⟨(1,1),(1,-1),(-1,1),(-1,-1),?_⟩
    simp only [table,q,List.map_cons,List.map_nil,List.cons.injEq]
    grind

theorem fourGraph (s : K) (hs : s*s=3) (a b c d e f : Bool)
    (h : ¬ (a = b ∧ a = c ∧ a = d ∧ a = e ∧ a = f)) :
    ∃ A B C D : P K, ∃ l ∈ layouts, table A B C D = l.map NatCast.natCast ∧
      ∀ i j : Nat, i < 6 → j < 6 → (sig a b c d e f)[i]? = (sig a b c d e f)[j]? →
        (table A B C D)[i]? = (table A B C D)[j]? := by
  obtain ⟨l,hl,hf⟩ := List.any_eq_true.mp (classify a b c d e f h)
  obtain ⟨A,B,C,D,t⟩ := realize s hs l hl
  refine ⟨A,B,C,D,l,hl,t,?_⟩
  intro i j hi hj eq
  rw [t,List.getElem?_map,List.getElem?_map,sound _ _ hf i j hi hj eq]
