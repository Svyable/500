module

public import SecondVeto

@[expose] public section
/-! A nonzero test with prescribed labels keeps every prescription after freezing. -/

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def Blank (a b : I) (B : Matrix I I K) (i x : I) : Prop :=
  ∀ r : Perm I, placed (couple a b 1 B r) ≠ 0 → r i ≠ x

lemma select_marks {a b : I} (ab : a ≠ b) (B Y : Matrix I I K) (nb : B.det ≠ 0)
    (by' : B * Y = 1) (f : I → Option I) (U : I → Matrix I I K)
    (hf : ∀ i, U i = (f i).elim 1 (proj B Y))
    (nz : placed (fun k l => if k = a then lock 1 l else if k = b then U l else 1) ≠ 0) :
    ∃ r : Perm I, placed (couple a b 1 B r) ≠ 0 ∧ ∀ i x, f i = some x → r i = x := by
  let H := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => H k *
    (if k = a then lock 1 l else if k = b then U l else 1)
  have g : placed G ≠ 0 := by
    unfold G
    rw [transfer]
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) nz
    intro k _
    by_cases e : k = b <;> simp [H,e,nb]
  obtain ⟨q,hq⟩ := can_freeze {b} G g
  have ne (l : I) : G b l (q b l) ≠ 0 := by
    intro m
    apply hq
    apply sum_eq_zero
    intro t _
    have z : (ThreeMarks.col (freeze {b} G q) t l).det = 0 := by
      apply det_eq_zero_of_column_eq_zero b
      intro x
      by_cases e : t b l = q b l <;> simp [ThreeMarks.col,freeze,lock,e,m]
    rw [prod_eq_zero (mem_univ l) z,mul_zero]
  have mark (i x : I) (e : f i = some x) : G b i = lock B x := by
    simp only [G,H,ite_eq_right ab.symm,ite_true,hf,e,Option.elim]
    ext u v
    have eq : (B * proj B Y x) u v = (B * Y) u x * B x v := by
      simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
    rw [eq,by']
    by_cases ux : u = x <;> simp [lock,Matrix.one_apply,ux]
  have key (i x : I) (e : f i = some x) : q b i = x := by
    by_contra bad
    apply ne i
    rw [mark i x e]
    ext t
    simp [lock,bad]
  have eq (l : I) : G b l (q b l) = B (q b l) := by
    cases e : f l with
    | none => simp [G,H,ab.symm,hf,e]
    | some x => rw [mark l x e,key l x e]; ext t; simp [lock]
  have same : freeze {b} G q = couple a b 1 B (q b) := by
    funext k l
    by_cases e : k = b
    · subst k
      ext r t
      by_cases u : r = q b l <;> simp [freeze,lock,couple,ab.symm,u,eq]
    · simp [freeze,couple,e,H,G]
  exact ⟨q b,by rwa [← same],key⟩

lemma blank_one {a b i x : I} (ab : a ≠ b) {B Y : Matrix I I K} (nb : B.det ≠ 0)
    (by' : B * Y = 1) (hx : Blank a b B i x) (j : I) :
    placed (grid a b i j (proj B Y x) 1) = 0 := by
  by_contra bad
  obtain ⟨r,h,k⟩ := select_marks ab B Y nb by' (fun l => if l=i then some x else none)
    (fun l => if l=i then proj B Y x else if l=j then 1 else 1)
    (by intro l; split_ifs <;> rfl) bad
  exact hx r h (k i x (by simp))

lemma blank_two {a b i j x y : I} (ab : a ≠ b) (ij : i ≠ j)
    {B Y : Matrix I I K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (hx : ∀ r : Perm I, placed (couple a b 1 B r) ≠ 0 → r i = x → r j ≠ y) :
    placed (grid a b i j (proj B Y x) (proj B Y y)) = 0 := by
  by_contra bad
  obtain ⟨r,h,k⟩ := select_marks ab B Y nb by'
    (fun l => if l=i then some x else if l=j then some y else none)
    (fun l => if l=i then proj B Y x else if l=j then proj B Y y else 1)
    (by intro l; split_ifs <;> rfl) bad
  exact hx r h (k i x (by simp)) (k j y (by simp [ij.symm]))

lemma blank_three {a b i j k x : I} (ab : a ≠ b)
    {B Y : Matrix I I K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (hx : Blank a b B i x) (y z : I) :
    placed (net a b i j k (proj B Y x) (proj B Y y) (proj B Y z)) = 0 := by
  by_contra bad
  obtain ⟨r,h,u⟩ := select_marks ab B Y nb by'
    (fun l => if l=i then some x else if l=j then some y else if l=k then some z else none)
    (fun l => if l=i then proj B Y x else if l=j then proj B Y y else
      if l=k then proj B Y z else 1)
    (by intro l; split_ifs <;> rfl) bad
  exact hx r h (u i x (by simp))

end PrimeRota.Two
