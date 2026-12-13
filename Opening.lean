module

public import Binary
public import Strategy

@[expose] public section

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]


lemma right (G : Cells I K) (A : Matrix I I K) :
    placed (fun i j => G i j * A) = (∏ _i : I, A.det) * placed G := by
  have col' (p : Board I) (j : I) :
      ThreeMarks.col (fun i j => G i j * A) p j = Aᵀ * ThreeMarks.col G p j := by
    ext x i
    simp [ThreeMarks.col,Matrix.mul_apply,mul_comm]
  rw [placed,placed,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [col',det_mul,det_transpose,prod_mul_distrib]
  ring

def FilterRow (B U : Matrix I I K) := ∀ r, (B * U) r = B r ∨ (B * U) r = 0

lemma filter_proj (B Y : Matrix I I K) (by' : B * Y = 1) (x : I) :
    FilterRow B (proj B Y x) := by
  intro r
  have e (t : I) : (B * proj B Y x) r t = (B * Y) r x * B x t := by
    simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
  by_cases h : r = x
  · left; subst r; ext t; rw [e,by',one_apply_eq,one_mul]
  · right; ext t; rw [e,by',one_apply_ne h,zero_mul]; rfl

def couple (a b : I) (A B : Matrix I I K) (r : Perm I) : Cells I K := fun l j =>
  if l = a then lock A j else if l = b then lock B (r j) else 1

lemma keep (a b i j : I) (ab : a ≠ b) (B U V : Matrix I I K)
    (nb : B.det ≠ 0) (hu : FilterRow B U) (hv : FilterRow B V)
    (nz : placed (grid a b i j U V) ≠ 0) :
    ∃ r, placed (couple a b 1 B r) ≠ 0 := by
  let H := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => H k * grid a b i j U V k l
  have g : placed G ≠ 0 := by
    unfold G
    rw [transfer]
    refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) nz
    intro k _
    by_cases e : k = b <;> simp [H,e,nb]
  obtain ⟨q,hq⟩ := can_freeze {b} G g
  have eq (l : I) : G b l (q b l) = B (q b l) := by
    have m : G b l (q b l) = B (q b l) ∨ G b l (q b l) = 0 := by
      simp only [G,H,grid,ite_true,ite_eq_right ab.symm]
      split_ifs
      · exact hu _
      · exact hv _
      · simp
    rcases m with m|m
    · exact m
    exfalso
    apply hq
    apply sum_eq_zero
    intro t _
    have z : (ThreeMarks.col (freeze {b} G q) t l).det = 0 := by
      apply det_eq_zero_of_column_eq_zero b
      intro x
      by_cases e : t b l = q b l <;> simp [ThreeMarks.col,freeze,lock,e,m]
    rw [prod_eq_zero (mem_univ l) z,mul_zero]
  have same : freeze {b} G q = couple a b 1 B (q b) := by
    funext k l
    by_cases e : k = b
    · subst k
      ext r t
      by_cases u : r = q b l <;> simp [freeze,lock,couple,ab.symm,u,eq]
    · simp [freeze,couple,e,H,G,grid]
  exact ⟨q b,by rwa [← same]⟩

lemma transport (a b : I) (ab : a ≠ b) (A B : Matrix I I K) (r : Perm I)
    (ha : A.det ≠ 0) (h : placed (couple a b 1 (B * A⁻¹) r) ≠ 0) :
    placed (couple a b A B r) ≠ 0 := by
  let H : I → Matrix I I K := fun k => if k = a ∨ k = b then 1 else A
  have eq : (fun k l => couple a b 1 (B * A⁻¹) r k l * A) =
      fun k l => H k * couple a b A B r k l := by
    have lock_mul (M : Matrix I I K) (x : I) : lock M x * A = lock (M * A) x := by
      ext t y
      by_cases ne : t = x <;> simp [Matrix.mul_apply,lock,ne]
    funext k l
    by_cases u : k = a
    · subst k; simp [H,couple,lock_mul]
    by_cases v : k = b
    · subst k
      simp [H,couple,ab.symm,lock_mul,Matrix.mul_assoc,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha)]
    simp [H,couple,u,v]
  have nz : placed (fun k l => couple a b 1 (B * A⁻¹) r k l * A) ≠ 0 := by
    rw [right]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => ha) h
  rw [eq,transfer] at nz
  exact right_ne_zero_of_mul nz

end PrimeRota.Two
