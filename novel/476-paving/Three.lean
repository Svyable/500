import Triples
import Certificate

namespace Paving
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

private def threeMap {β : Type*} (a b c : β) (i : I) : β :=
  match i.val with | 0 => a | 1 => b | _ => c

private theorem threeInj {x y z : I} (h : distinct x y z) :
    Function.Injective (threeMap x y z) := by
  obtain ⟨a,b,c⟩ := h
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [threeMap] at e; grind)

private theorem labels (P : Table) (r : Rules P) :
    ∃ f : I → I → I, (∀ i, Function.Injective (f i)) ∧
      ∀ j, P j (f 0 j) (f 1 j) (f 2 j) := by
  by_contra no
  apply unblocked P r
  intro a b c d e f g h i u v w x y z
  apply no
  refine ⟨threeMap (threeMap a b c) (threeMap d e f) (threeMap g h i),?_,?_⟩
  · intro j
    fin_cases j
    · exact threeInj u
    · exact threeInj v
    · exact threeInj w
  · intro j
    fin_cases j
    · exact x
    · exact y
    · exact z

set_option maxHeartbeats 1200000

theorem base_three {S : Finset ι} {B : ι → Finset α} {G : ι → Finset α → Prop}
    (H : Instance S B G) (n : S.card = 3) : Solved S B G := by
  let E : I ≃ ↥S := (Finset.equivFinOfCardEq n).symm
  let row := fun i : I => (E i).val
  let lab (j : ι) : I := if hj : j ∈ S then E.symm ⟨j,hj⟩ else 0
  have mem (i : I) : row i ∈ S := (E i).property
  have right (i : ι) (hi : i ∈ S) : row (lab i) = i := by
    simp [row,lab,hi]
  have left (i : I) : lab (row i) = i := by
    simp [lab,row]
  let R (i : I) : I ≃ ↥(B (row i)) :=
    (Finset.equivFinOfCardEq ((H.size (row i) (mem i)).trans n)).symm
  let g (i j : I) := (R i j).val
  have gm (i j : I) : g i j ∈ B (row i) := (R i j).property
  have inj (i : I) : Function.Injective (g i) :=
    fun _ _ e => (R i).injective (Subtype.ext e)
  have apart {i j : I} (ne : i ≠ j) (x y : I) : g i x ≠ g j y := by
    have ij : row i ≠ row j := fun eq => ne (E.injective (Subtype.ext eq))
    intro e
    exact disjoint_left.mp (H.apart (row i) (mem i) (row j) (mem j) ij)
      (gm i x) (e.symm ▸ gm j y)
  have good (i : I) : G (row i) {g i 0,g i 1,g i 2} := by
    have e : ({g i 0,g i 1,g i 2} : Finset α) = B (row i) := by
      ext x
      simp only [mem_insert,mem_singleton]
      constructor
      · rintro (rfl|rfl|rfl) <;> apply gm
      · intro hx
        obtain ⟨j,hj⟩ := (R i).surjective ⟨x,hx⟩
        have h : x = g i j := (congrArg Subtype.val hj).symm
        fin_cases j
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    rw [e]
    exact H.good _ (mem i)
  obtain ⟨f,fi,fg⟩ := labels _ (test_rules g (fun i => G (row i)) inj apart
    (fun i => H.flex _ (mem i)) good)
  let A (i j : ι) := g (lab i) (f (lab i) (lab j))
  refine ⟨A,?_,?_,?_⟩
  · intro i hi j _
    have h := gm (lab i) (f (lab i) (lab j))
    rw [right i hi] at h
    exact h
  · intro i _ j hj k hk e
    have eq := fi _ (inj (lab i) e)
    exact (right j hj).symm.trans ((congrArg row eq).trans (right k hk))
  · intro j hj
    let V := fun i => g i (f i (lab j))
    have img : S.image (fun i => A i j) = {V 0,V 1,V 2} := by
      ext x
      simp only [mem_image,mem_insert,mem_singleton]
      constructor
      · rintro ⟨i,_,rfl⟩
        change V (lab i) = V 0 ∨ V (lab i) = V 1 ∨ V (lab i) = V 2
        have cases : lab i = 0 ∨ lab i = 1 ∨ lab i = 2 :=
          (show ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 by decide) (lab i)
        rcases cases with h|h|h <;> simp [h]
      · have eq (i : I) : A (row i) j = V i := by simp [A,V,left]
        rintro (rfl|rfl|rfl)
        · exact ⟨_,mem 0,eq 0⟩
        · exact ⟨_,mem 1,eq 1⟩
        · exact ⟨_,mem 2,eq 2⟩
    rw [img]
    have val : G (row (lab j)) {V 0,V 1,V 2} := fg (lab j)
    rwa [right j hj] at val

#print axioms base_three
end Paving
