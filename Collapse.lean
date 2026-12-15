module

public import Axis

@[expose] public section
namespace PrimeRota.Sparse
open Finset Equiv
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

lemma thin_of_placements (two : (2:K) ≠ 0) (hn : 8 ≤ Fintype.card I)
    (F : I → I → K) (S : Finset (Perm I)) (few : S.card + 4 < 2 * Fintype.card I)
    (mask : ∀ i j x y, i ≠ j → x ≠ y →
      (∀ r ∈ S, r i = x → r j ≠ y) → (∀ r ∈ S, r i = y → r j ≠ x) →
      F x i + F x j + (F y i + F y j) = 0) : Thin F := by
  intro i j ij
  let L := S.image (fun r => (r i,r j))
  let R := S.image (fun r => (r j,r i))
  have l : L.card ≤ S.card := card_image_le
  have r : R.card ≤ S.card := card_image_le
  have u := card_union_le L R
  apply single two hn _ (L ∪ R) (by omega)
  intro x y xy ex
  by_contra neq
  apply ex
  refine mask i j x y ij xy ?_ ?_
  · intro a ha ax ay
    exact neq (mem_union_left _ (mem_image.mpr ⟨a,ha,by simp [ax,ay]⟩))
  · intro a ha ay ax
    exact neq (mem_union_right _ (mem_image.mpr ⟨a,ha,by simp [ax,ay]⟩))

lemma rectangle (two : (2:K) ≠ 0) (hn : 8 ≤ Fintype.card I)
    (F : I → I → K) (S : Finset (Perm I)) (few : S.card + 4 < 2 * Fintype.card I)
    (mask : ∀ i j x y, i ≠ j → x ≠ y →
      (∀ r ∈ S, r i = x → r j ≠ y) → (∀ r ∈ S, r i = y → r j ≠ x) →
      F x i + F x j + (F y i + F y j) = 0)
    {d : K} (sum : ∀ x, ∑ i, F x i = d) : ∀ x i, F x i = 0 := by
  refine array_zero two (by omega) (thin_of_placements two hn F S few mask) ?_ sum
  let T := S.image (fun r => r.symm)
  have lt : T.card ≤ S.card := card_image_le
  apply thin_of_placements two hn _ T (by omega)
  intro x y i j xy ij left right
  have eq := mask i j x y ij xy
    (fun r hr v w => left r.symm (mem_image_of_mem _ hr)
      (r.symm_apply_eq.mpr v.symm) (r.symm_apply_eq.mpr w.symm))
    (fun r hr v w => right r.symm (mem_image_of_mem _ hr)
      (r.symm_apply_eq.mpr w.symm) (r.symm_apply_eq.mpr v.symm))
  simp only [flip]
  rw [add_add_add_comm]
  exact eq

end PrimeRota.Sparse

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

theorem collapse (h : 7 ≤ p) {a b : D} (ab : a ≠ b) {B Y : Matrix D D K}
    (nb : B.det ≠ 0) (by' : B * Y = 1) (S : Finset (Perm D)) (few : S.card + 4 < 2 * (p+1))
    (all : ∀ r, placed (couple a b 1 B r) ≠ 0 → r ∈ S) :
    Flat B Y ∧ (W a b a b b a : K) = -2 * (M a b a b : K) := by
  let A := (W a b a b b a : K)
  let m := (M a b a b : K)
  let c := A - 2*m
  let F := fun x i => c + 4*m*(B x i * Y i x)
  have odd : 2 < p := by omega
  have two := odd_ne K odd
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have sm (x : D) : ∑ i, F x i = c + 4*m := by
    simp only [F,sum_add_distrib,sum_const,card_univ,sz,nsmul_eq_mul,← mul_sum,
      ← Matrix.mul_apply,by',one_apply_eq]
    simp
  have zero : ∀ x i, F x i = 0 := by
    refine Sparse.rectangle two (by omega) F S (by omega) ?_ sm
    intro i j x y ij xy f g
    have r := empty_pair odd ab ij xy by'
      (blank_two ab ij nb by' (fun r hr => f r (all r hr)))
      (blank_two ab ij nb by' (fun r hr => g r (all r hr)))
    unfold F c A m
    linear_combination 4*r
  have z : c + 4*m = 0 := by rw [← sm a]; simp [zero]
  have ne : 4*m ≠ 0 := by
    rw [show (4:K) = 2*2 by ring]
    exact mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
  constructor
  · intro x i
    apply mul_left_cancel₀ ne
    have u := zero x i
    unfold F at u
    linear_combination u - z
  · change A = -2*m
    unfold c at z
    linear_combination z

end PrimeRota.Two
