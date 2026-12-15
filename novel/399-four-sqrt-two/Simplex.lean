module

public import Transport

@[expose] public section

/-! A nine-word simplex saturates the packing bound. -/
namespace Contact399
open Finset
open scoped Classical

def simplexRow (x : Fin 9) (i : Fin 4) : Fin 3 :=
  let a : Fin 3 := ⟨x.val / 3, by omega⟩
  let b : Fin 3 := ⟨x.val % 3, by omega⟩
  if i = 0 then a else if i = 1 then b else if i = 2 then a+b else a+b+b

def simplex : Finset (W 4) := univ.image simplexRow

set_option maxHeartbeats 4000000 in
theorem simplex_tri : Trifferent simplex := by
  have t : ∀ x y z : Fin 9, x ≠ y → x ≠ z → y ≠ z → ∃ i : Fin 4,
      simplexRow x i ≠ simplexRow y i ∧ simplexRow x i ≠ simplexRow z i ∧
        simplexRow y i ≠ simplexRow z i := by decide +kernel
  intro x hx y hy z hz xy xz yz
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  exact t u v w (fun e => xy (congrArg simplexRow e))
    (fun e => xz (congrArg simplexRow e)) (fun e => yz (congrArg simplexRow e))

theorem simplex_size : simplex.card = 9 := by
  have inj : Function.Injective simplexRow := by
    have eq : ∀ x y : Fin 9, simplexRow x 0 = simplexRow y 0 →
        simplexRow x 1 = simplexRow y 1 → x = y := by decide +kernel
    exact fun x y h => eq x y (congrFun h 0) (congrFun h 1)
  rw [simplex,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

set_option maxHeartbeats 2000000 in
theorem simplex_sum (f : ℕ → ℚ) :
    (∑ I, coll simplex I * f I.card) = 72 * (f 0 + f 1) := by
  have eq : ∀ x y : Fin 9, x ≠ y → ∃ i : Fin 4, ∀ j : Fin 4,
      simplexRow x j = simplexRow y j ↔ j = i := by decide +kernel
  have each (x : W 4) (mx : x ∈ simplex) (y : W 4) (my : y ∈ simplex) :
      (∑ I : Finset (Fin 4), (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I.card) =
        (if x ≠ y ∧ True ∧ True then (1:ℚ) else 0) * (f 0 + f 1) := by
    by_cases e : x = y
    · simp [e]
    obtain ⟨u,_,rfl⟩ := mem_image.mp mx
    obtain ⟨v,_,rfl⟩ := mem_image.mp my
    obtain ⟨i,hi⟩ := eq u v (fun h => e (congrArg simplexRow h))
    have a (I : Finset (Fin 4)) : Agree I (simplexRow u) (simplexRow v) ↔
        I ∈ ({i} : Finset (Fin 4)).powerset := by
      simp [Agree,hi,mem_powerset,subset_iff]
    have ne : (simplexRow u ≠ simplexRow v) = True := propext (iff_true_intro e)
    simp only [ne,true_and,a,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,ite_true]
    have ps : ({i} : Finset (Fin 4)).powerset = {∅,{i}} := by
      change (insert i (∅ : Finset (Fin 4))).powerset = _
      rw [powerset_insert]
      simp
    rw [ps,sum_insert (by simp),sum_singleton,card_empty,card_singleton]
  unfold coll
  simp only [sum_mul]
  rw [sum_comm]
  have row (x : W 4) (mx : x ∈ simplex) :
      (∑ I : Finset (Fin 4), ∑ y ∈ simplex,
        (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I.card) =
      ∑ y ∈ simplex, (if x ≠ y ∧ True ∧ True then (1:ℚ) else 0) * (f 0 + f 1) := by
    rw [sum_comm]
    exact sum_congr rfl (each x mx)
  rw [sum_congr rfl row]
  simp only [← sum_mul]
  rw [offdiag simplex (fun _ => True)]
  norm_num [simplex_size]

theorem saturation : Trifferent simplex ∧ simplex.card = 9 ∧
    (holes simplex).card = 9 ∧ contacts simplex = 36 ∧ faults simplex = ∅ := by
  have h := simplex_tri
  have o := occupancy h
  have a := simplex_sum (fun _ => 1)
  have b := simplex_sum (fun k => k)
  simp only [mul_one] at a
  rw [a,simplex_size] at o
  norm_num at o
  have z : ((holes simplex).card : ℚ) = 9 := by linarith
  have zn : (holes simplex).card = 9 := by exact_mod_cast z
  have c := contact_moment h
  rw [sum_congr rfl (fun I _ => mul_comm (I.card : ℚ) (coll simplex I)),b] at c
  norm_num at c
  have e : (contacts simplex : ℚ) = 36 := by linarith
  have ez : contacts simplex = 36 := by exact_mod_cast e
  refine ⟨h,simplex_size,zn,ez,card_eq_zero.mp ?_⟩
  have := transport h
  omega

end Contact399
