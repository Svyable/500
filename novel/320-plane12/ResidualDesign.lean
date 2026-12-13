import Residual
import Subplanes

/-! Convert a rational residual matrix into the design used by the
subplane bounds. The off-diagonal equations are essential here. -/
namespace ProofAtlas500.Plane12Residual
open Finset ProofAtlas500.Plane12

abbrev Matrix40 := Fin 130 → Fin 40 → ℚ

def support (N : Matrix40) (i : Fin 130) : Finset (Fin 40) :=
  univ.filter fun j => N i j = 1

/-- Matrix inputs use no integrality, column sum, diagonal or trace premise. -/
structure Equations (N : Matrix40) : Prop where
  box : ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1
  row : ∀ i, ∑ j, N i j = 4
  off : ∀ j k, j ≠ k → ∑ i, N i j * N i k = 1

variable {N : Matrix40}

theorem Equations.integral (h : Equations N) : ∀ i j, N i j = 0 ∨ N i j = 1 := by
  apply residual_collapse N h.box h.row
  have col (j : Fin 40) :
      (∑ i, (N i j)^2) + 39 = ∑ i, N i j * 4 := by
    let g := fun k => ∑ i, N i j * N i k
    have aux : (∑ k ∈ univ.erase j, g k) = 39 := by
      rw [sum_congr rfl (fun k hk => h.off j k (Ne.symm (mem_erase.mp hk).1))]
      norm_num
    rw [← aux,add_comm]
    simp only [pow_two]
    change (∑ k ∈ univ.erase j, g k) + g j = _
    rw [sum_erase_add _ _ (mem_univ j)]
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,h.row i]
  have tot := sum_congr (s₁ := univ) rfl (fun j _ => col j)
  rw [sum_add_distrib,sum_comm,sum_const,sum_comm (s := univ) (t := univ)
    (f := fun j i => N i j * 4)] at tot
  simp_rw [← sum_mul,h.row] at tot
  norm_num at tot
  linarith

theorem Equations.four (h : Equations N) (i : Fin 130) : (support N i).card = 4 := by
  have e : (∑ j, N i j) = ∑ j, if N i j = 1 then (1 : ℚ) else 0 := by
    apply sum_congr rfl
    intro j _
    rcases h.integral i j with a|a <;> simp [a]
  rw [h.row i,sum_boole] at e
  unfold support
  exact_mod_cast e.symm

theorem Equations.unique (h : Equations N) (j k : Fin 40) (jk : j ≠ k) :
    ∃! i, j ∈ support N i ∧ k ∈ support N i := by
  have eq : (∑ i, N i j * N i k) =
      ∑ i, if j ∈ support N i ∧ k ∈ support N i then (1 : ℚ) else 0 := by
    apply sum_congr rfl
    intro i _
    rcases h.integral i j with a|a <;> rcases h.integral i k with b|b <;>
      simp [support,a,b]
  rw [h.off j k jk,sum_boole] at eq
  have sz : (univ.filter fun i => j ∈ support N i ∧ k ∈ support N i).card = 1 := by
    exact_mod_cast eq.symm
  simpa using card_eq_one_iff_existsUnique.mp sz

def Equations.design (h : Equations N) : Design (Fin 40) where
  X := univ
  lines := univ.image (support N)
  size := by simp
  inside := fun _ _ => subset_univ _
  four := by
    intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact h.four i
  join := by
    intro j _ k _ jk
    obtain ⟨i,hi,u⟩ := h.unique j k jk
    refine ⟨support N i,⟨mem_image_of_mem _ (mem_univ i),hi⟩,?_⟩
    rintro L ⟨hl,jl,kl⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    exact congrArg (support N) (u t ⟨jl,kl⟩)

/-- Eleven closed 13-column sets force a row supported in three of them. -/
theorem residual_shared_row (h : Equations N) (T : Finset (Finset (Fin 40)))
    (size : ∀ A ∈ T, A.card = 13)
    (closed : ∀ A ∈ T, ∀ i, 2 ≤ (support N i ∩ A).card → support N i ⊆ A)
    (many : 11 ≤ T.card) :
    ∃ i, 3 ≤ (T.filter fun A => support N i ⊆ A).card := by
  have fl : ∀ A ∈ T, h.design.Flat A := by
    intro A ha
    refine ⟨subset_univ _,size A ha,?_⟩
    intro L hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact closed A ha i
  obtain ⟨L,hl,e⟩ := h.design.eleven_force_shared_line T fl many
  obtain ⟨i,_,rfl⟩ := mem_image.mp hl
  exact ⟨i,e⟩

#print axioms Equations.integral
#print axioms Equations.four
#print axioms Equations.unique
#print axioms Equations.design
#print axioms residual_shared_row

end ProofAtlas500.Plane12Residual
