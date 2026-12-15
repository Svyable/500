module

public import Marked

@[expose] public section
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma sum_marked {a b : I} (ab : a ≠ b) (B Y : Matrix I I K) (by' : B * Y = 1)
    (i j x : I) :
    (∑ r : Perm I with r i = x, placed (couple a b 1 B r)) =
      (∏ k, (if k = b then B else 1).det) *
        placed (grid a b i j (proj B Y x) 1) := by
  let U : I → Matrix I I K := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => U k * grid a b i j (proj B Y x) 1 k l
  change _ = (∏ k, (U k).det) * _
  rw [← transfer]
  change _ = placed G
  have e : G b i = lock B x := by
    simp only [G,U,grid,ite_eq_right ab.symm,ite_true]
    ext u v
    have eq : (B * proj B Y x) u v = (B * Y) u x * B x v := by
      simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
    rw [eq,by']
    by_cases ux : u = x <;> simp [lock,Matrix.one_apply,ux]
  have part (r : Perm I) (hr : r i = x) :
      couple a b 1 B r = freeze {b} G (reset {b} (fun _ => r)) := by
    funext k l
    by_cases ka : k = a
    · subst k; simp [couple, freeze, G, U, ab, grid]
    by_cases kb : k = b
    · subst k
      by_cases li : l = i
      · subst l
        ext u v
        by_cases ux : u = x <;> simp [freeze,couple,reset,e,ab.symm,lock,hr,ux]
      · simp [couple,freeze,reset,G,U,ab.symm,grid,li]
    · simp [couple,freeze,G,U,ka,kb,grid]
  have restr (r : Perm I) (q : Board I) :
      reset ({b} : Finset I) (fun _ => r) = reset {b} q ↔ r = q b := by
    constructor
    · intro h
      simpa [reset] using congrFun h b
    · intro h
      funext k
      by_cases kb : k = b
      · subst k; simp [reset,h]
      · simp [reset,kb]
  simp only [placed]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ r : Perm I with r i = x, sg K q * (if r = q b then ∏ l, (col G q l).det else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [part r (mem_filter.mp hr).2, cols]
      simp only [restr]
    _ = _ := by
      rw [← mul_sum]
      by_cases h : q b i = x
      · simp [h]
      have z : (col G q i).det = 0 := by
        apply det_eq_zero_of_column_eq_zero b
        intro u
        simp [ThreeMarks.col,e,lock,h]
      simp [prod_eq_zero (f := fun l => (col G q l).det) (mem_univ i) z]

lemma missing_two {J : Type} [Fintype J] [DecidableEq J] (f : J → I) (w : J → K)
    (sum : ∀ x, ∑ j with f j = x, w j = 0)
    (few : (univ.filter (fun j => w j ≠ 0)).card + 4 < 2 * Fintype.card I) :
    ∃ x y, x ≠ y ∧ (∀ j, w j ≠ 0 → f j ≠ x) ∧ (∀ j, w j ≠ 0 → f j ≠ y) := by
  let S := univ.filter fun j => w j ≠ 0
  let T := S.image f
  have double (x : I) (hx : x ∈ T) : 2 ≤ (S.filter fun j => f j = x).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have n := (mem_filter.mp hj).2
    obtain ⟨b,hb,bj,bn⟩ := Cancellation.exists_second_in_slice w _ (sum (f j))
      (mem_filter.mpr ⟨mem_univ j,rfl⟩) n
    exact one_lt_card.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,bn⟩,(mem_filter.mp hb).2⟩,
      j,mem_filter.mpr ⟨hj,rfl⟩,bj⟩
  have le : T.card * 2 ≤ S.card := by
    have h := sum_le_sum double
    rw [sum_card_fiberwise_eq_card_filter] at h
    simpa using h.trans (card_filter_le _ _)
  have large : 1 < (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ]
    change S.card + 4 < _ at few
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp large
  have miss (t) (ht : t ∈ univ \ T) (j) (hj : w j ≠ 0) : f j ≠ t := by
    rintro rfl
    exact (mem_sdiff.mp ht).2 (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact ⟨x,y,xy,miss x hx,miss y hy⟩

end PrimeRota.Two
