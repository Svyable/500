module

public import Sparse

@[expose] public section
namespace PrimeRota.Sparse
open Finset Equiv
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def Thin (F : I → I → K) : Prop :=
  ∀ i j, i ≠ j → (univ.filter fun x => F x i + F x j ≠ 0).card ≤ 1

lemma axis {F : I → I → K} (two : (2:K) ≠ 0) (hn : 5 ≤ Fintype.card I)
    (hc : Thin F) (hr : Thin (flip F)) (x : I) :
    (univ.filter fun i => F x i ≠ 0).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra ij
  have nx := (mem_filter.mp hi).2
  have ny := (mem_filter.mp hj).2
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < (univ : Finset I).card by simp [ij]; omega)
  simp at hk
  let t := fun a b => univ.filter fun y => F y a + F y b ≠ 0
  have little : ((insert x (t i j ∪ t i k ∪ t j k))).card < (univ : Finset I).card := by
    have h1 : (t i j).card ≤ 1 := hc i j ij
    have h2 : (t i k).card ≤ 1 := hc i k (Ne.symm hk.1)
    have h3 : (t j k).card ≤ 1 := hc j k (Ne.symm hk.2)
    rw [card_univ]
    have a := card_union_le (t i j) (t i k)
    have b := card_union_le (t i j ∪ t i k) (t j k)
    have c := card_insert_le x (t i j ∪ t i k ∪ t j k)
    omega
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card little
  simp only [t,mem_insert,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hy
  obtain ⟨yx,⟨eij,eik⟩,ejk⟩ := hy
  have zi : F y i = 0 := by
    apply (mul_eq_zero.mp (show 2 * F y i = 0 by linear_combination eij + eik - ejk)).resolve_left two
  have zj : F y j = 0 := by simpa [zi] using eij
  exact ij (card_le_one.mp (hr x y (Ne.symm yx)) i (mem_filter.mpr ⟨mem_univ _,by simp [flip,zi,nx]⟩) j (mem_filter.mpr ⟨mem_univ _,by simp [flip,zj,ny]⟩))

lemma array_zero {F : I → I → K} (two : (2:K) ≠ 0) (hn : 5 ≤ Fintype.card I)
    (hc : Thin F) (hr : Thin (flip F)) {d : K} (sum : ∀ x, ∑ i, F x i = d) :
    ∀ x i, F x i = 0 := by
  intro x i
  by_contra ne
  have other (j) (ji : j ≠ i) : F x j = 0 := by
    by_contra z
    exact ji (card_le_one.mp (axis two hn hc hr x) j (by simp [z]) i (by simp [ne]))
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y,yx⟩ := exists_ne x
  have yi : F y i = 0 := by
    by_contra z
    exact yx (card_le_one.mp (axis two hn hr hc i) y (mem_filter.mpr ⟨mem_univ _,z⟩) x (mem_filter.mpr ⟨mem_univ _,ne⟩))
  have allzero (j) : F y j = 0 := by
    by_cases ji : j = i
    · exact ji ▸ yi
    by_contra z
    exact ji (card_le_one.mp (hr x y (Ne.symm yx)) j (mem_filter.mpr ⟨mem_univ _,by simp [flip,other j ji,z]⟩)
      i (mem_filter.mpr ⟨mem_univ _,by simp [flip,yi,ne]⟩))
  have e := (sum x).trans (sum y).symm
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ji => other j ji)] at e
  simp only [allzero,sum_const_zero] at e
  exact ne e

end PrimeRota.Sparse
