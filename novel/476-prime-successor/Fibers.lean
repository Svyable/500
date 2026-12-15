import Layer

namespace Branching
open ThreeMarks Finset Equiv Matrix Function
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
variable (s : Finset I) (B : I → Matrix I I K) (p : Board I) (l : I)
    (r : Perm I)

theorem layer_add (g : I → I → K) (i : I) (x y : I → K) :
    placed (layer s B p l r (update g i (x+y))) =
    placed (layer s B p l r (update g i x)) + placed (layer s B p l r (update g i y)) := by
  simp only [ThreeMarks.expand, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let f := fun (u : I → K) (j k : I) => layer s B p l r (update g i u) j k (a j k) (b k j)
  have split (u : I → K) :
      (∏ j, ∏ k, f u j k) =
      (f u l i * ∏ k ∈ univ.erase i, f 0 l k) * ∏ j ∈ univ.erase l, ∏ k, f 0 j k := by
    rw [← mul_prod_erase _ _ (mem_univ l), ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · congr 1
      refine prod_congr rfl fun k hk => ?_
      simp [f,layer,(mem_erase.mp hk).1]
    · refine prod_congr rfl fun j hj => prod_congr rfl fun k _ => ?_
      simp [f,layer,(mem_erase.mp hj).1]
  have add : f (x+y) l i = f x l i + f y l i := by
    by_cases h : a l i = r i <;> simp [f,layer,h]
  change sg K a * sg K b * (∏ j, ∏ k, f (x+y) j k) =
    sg K a * sg K b * (∏ j, ∏ k, f x j k) + sg K a * sg K b * (∏ j, ∏ k, f y j k)
  rw [split, split x, split y, add, add_mul, add_mul, mul_add]

/-- Changing the labels of the inserted vectors preserves nonvanishing. -/
theorem relabel (t : Perm I) (v : I → I → K)
    (nz : placed (layer s B p l r v) ≠ 0) : placed (layer s B p l t v) ≠ 0 := by
  let W : I → Matrix I I K := fun i => if i = l then
    (1 : Matrix I I K).submatrix (fun x => t (r.symm x)) id else 1
  have eq : (fun i j => W i * layer s B p l t v i j) = layer s B p l r v := by
    funext i j
    by_cases e : i = l
    · subst i
      ext x y
      simp [W,layer,Matrix.mul_apply,Matrix.one_apply,Equiv.symm_apply_eq]
    · simp [W,e,layer]
  rw [← eq, transfer] at nz
  exact right_ne_zero_of_mul nz

theorem layer_iff (A : Matrix I I K) :
    placed (layer s B p l r (fun j => A (r j))) ≠ 0 ↔
    ready (insert l s) (update B l A) (update p l r) := by
  unfold ready
  have eq : layer s B p l r (fun j => A (r j)) = fun i j =>
      if i ∈ insert l s then lock (update B l A i) (update p l r i j) else 1 := by
    funext i j
    by_cases e : i = l
    · subst i
      ext x y
      by_cases h : x = r j <;> simp [layer,lock,h]
    · simp [layer,e]
  rw [eq]

end Branching
#print axioms Branching.layer_add
#print axioms Branching.relabel
#print axioms Branching.layer_iff
