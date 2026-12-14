import Rectangle

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1200000

/-- A common center for all columns, even without a flatness assumption. -/
theorem column_concentration (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    ∃ d : K, ∀ i : D, (p-1)*(univ.filter fun x => B x i * Y i x ≠ d).card ≤
      12*(univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0).card := by
  let S := univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0
  let m := (M a b a b : K)
  let c := (W a b a b b a : K) - 2*m
  let F := fun x i => c + 4*m*(B x i * Y i x)
  let T := fun i j => univ.filter fun x => F x i + F x j ≠ 0
  have two := odd_ne K h
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have pair (i j : D) (ij : i ≠ j) : (p-1)*(T i j).card ≤ 4*S.card := by
    let L := S.image (fun r => (r i,r j))
    let R := S.image (fun r => (r j,r i))
    have cover (x y : D) (xy : x ≠ y) (ne : (F x i + F x j) + (F y i + F y j) ≠ 0) :
        (x,y) ∈ L ∪ R := by
      by_contra miss
      apply ne
      have r := empty_pair h ab ij xy by'
        (blank_two ab ij nb by' (fun r hr e f => miss
          (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
        (blank_two ab ij nb by' (fun r hr e f => miss
          (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,by simp [e,f]⟩))))
      unfold F c m
      linear_combination 4*r
    have d := (Sparse.density two (fun x => F x i + F x j) (L ∪ R) cover).1
    rw [sz,show p+1-2 = p-1 by omega] at d
    have l : L.card ≤ S.card := card_image_le
    have r : R.card ≤ S.card := card_image_le
    have u := card_union_le L R
    exact d.trans (by omega)
  refine ⟨-c / (4*m), fun i => ?_⟩
  obtain ⟨j,ji⟩ := exists_ne i
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset D).card < (univ : Finset D).card by
      rw [card_univ,sz]; simp [ji.symm]; omega)
  simp at hk
  have sub : (univ.filter fun x => B x i * Y i x ≠ -c / (4*m)) ⊆ T i j ∪ T i k ∪ T j k := by
    intro x hx
    by_contra bad
    simp only [T,mem_union,mem_filter,mem_univ,true_and,not_or,not_not,ne_eq] at bad
    have z : F x i = 0 := by
      apply mul_left_cancel₀ two
      linear_combination bad.1.1 + bad.1.2 - bad.2
    apply (mem_filter.mp hx).2
    have ne : 4*m ≠ 0 := by
      rw [show (4:K) = 2*2 by ring]
      exact mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply (eq_div_iff ne).mpr
    unfold F at z
    linear_combination z
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (le_refl _)))
  apply (Nat.mul_le_mul_left (p-1) bound).trans
  rw [Nat.mul_add,Nat.mul_add]
  have l := pair i j ji.symm
  have r := pair i k (Ne.symm hk.1)
  have u := pair j k (Ne.symm hk.2)
  change _ ≤ 12*S.card
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.column_concentration
