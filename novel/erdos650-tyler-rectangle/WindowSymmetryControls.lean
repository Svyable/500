import WindowSymmetryActualReplay

namespace Tyler650.WindowSymmetry
open Finset

/-- Exact boundary-strip ledger: a fractional start swaps outer bands
without a seam defect; an integer start moves the two internal boundary
marks across the half-open band convention. -/
theorem fractional_band_reflection (N : ℕ) (j : ℤ) :
    ((phaseLength N true-j ≤ N) ↔ (2*(N:ℤ) < j)) ∧
    (((N:ℤ) < phaseLength N true-j ∧ phaseLength N true-j ≤ 2*(N:ℤ)) ↔
      ((N:ℤ) < j ∧ j ≤ 2*(N:ℤ))) ∧
    ((2*(N:ℤ) < phaseLength N true-j) ↔ j ≤ N) := by
  change ((3*(N:ℤ)+1-j ≤ N) ↔ (2*(N:ℤ) < j)) ∧
    (((N:ℤ) < 3*(N:ℤ)+1-j ∧ 3*(N:ℤ)+1-j ≤ 2*(N:ℤ)) ↔ ((N:ℤ) < j ∧ j ≤ 2*(N:ℤ))) ∧
    ((2*(N:ℤ) < 3*(N:ℤ)+1-j) ↔ j ≤ N)
  omega

theorem integral_band_reflection (N : ℕ) (j : ℤ) :
    ((phaseLength N false-j ≤ N) ↔ (2*(N:ℤ) ≤ j)) ∧
    (((N:ℤ) < phaseLength N false-j ∧ phaseLength N false-j ≤ 2*(N:ℤ)) ↔
      ((N:ℤ) ≤ j ∧ j < 2*(N:ℤ))) ∧
    ((2*(N:ℤ) < phaseLength N false-j) ↔ j < N) := by
  change ((3*(N:ℤ)-j ≤ N) ↔ (2*(N:ℤ) ≤ j)) ∧
    (((N:ℤ) < 3*(N:ℤ)-j ∧ 3*(N:ℤ)-j ≤ 2*(N:ℤ)) ↔ ((N:ℤ) ≤ j ∧ j < 2*(N:ℤ))) ∧
    ((2*(N:ℤ) < 3*(N:ℤ)-j) ↔ j < N)
  omega

def translate (P : ℤ) (a : ℤ×ℤ) : ℤ×ℤ := (a.1+P,a.2)
def mirror (L : ℤ) (a : ℤ×ℤ) : ℤ×ℤ := (-L-a.1,L-a.2)
def transverse (P L : ℤ) (a : ℤ×ℤ) : ℤ×ℤ := translate P (mirror L a)

/-- Physical translation of the one-dimensional origin is perpendicular
to the mirror: it conjugates to the inverse, not a parallel glide. -/
theorem mirror_translate (P L : ℤ) (a : ℤ×ℤ) :
    mirror L (translate P a)=translate (-P) (mirror L a) := by
  rcases a with ⟨k,j⟩
  apply Prod.ext
  · dsimp [mirror,translate]
    ring
  · rfl

theorem transverse_square (P L : ℤ) (a : ℤ×ℤ) :
    transverse P L (transverse P L a)=a := by
  rcases a with ⟨k,j⟩
  apply Prod.ext <;> dsimp [transverse,mirror,translate] <;> ring

theorem transverse_not_parallel {P : ℤ} (hp : P≠0) (L : ℤ) (a : ℤ×ℤ) :
    transverse P L (transverse P L a)≠translate P (translate P a) := by
  rw [transverse_square]
  intro he
  have h := congrArg Prod.fst he
  simp only [translate] at h
  omega

/-- Parallel glide on the explicit period cover: the first coordinate is
the period index, the second a canonical residue. This is a different
action from physical reflection and does not buy another halving. -/
def liftedGlide (P L : ℤ) (a : ℤ×ℤ) : ℤ×ℤ :=
  (a.1+1,reflectResidue P L a.2)

def liftStart (P : ℤ) (a : ℤ×ℤ) : ℤ := a.2+P*a.1

theorem lifted_glide_square {P L : ℤ} (a : ℤ×ℤ) (ha : 0 ≤ a.2 ∧ a.2 < P) :
    liftedGlide P L (liftedGlide P L a)=(a.1+2,a.2) := by
  unfold liftedGlide
  dsimp
  rw [reflectResidue_twice,Int.emod_eq_of_lt ha.1 ha.2]
  congr 1
  ring

theorem lift_pool {S : Finset ℕ} {P : ℤ} (hP : CommonPeriod S P) (L : ℤ) (a : ℤ×ℤ) :
    pool S (liftStart P a) L=pool S a.2 L := by
  exact pool_translate (fun d hd => dvd_mul_of_dvd_left (hP d hd) _) a.2 L

theorem lifted_glide_card {S : Finset ℕ} {P : ℤ} (hP : CommonPeriod S P) (L : ℤ) (a : ℤ×ℤ) :
    (pool S (liftStart P (liftedGlide P L a)) L).card=
      (pool S (liftStart P a) L).card := by
  rw [lift_pool hP,lift_pool hP]
  exact reflectResidue_card hP L a.2

def parityGlide (P L : ℤ) (a : Bool×ℤ) : Bool×ℤ :=
  (!a.1,reflectResidue P L a.2)

theorem parityGlide_involution {P L : ℤ} (a : Bool×ℤ) (ha : 0 ≤ a.2 ∧ a.2 < P) :
    parityGlide P L (parityGlide P L a)=a := by
  unfold parityGlide
  dsimp
  rw [reflectResidue_twice,Int.emod_eq_of_lt ha.1 ha.2]
  simp

theorem parityGlide_free (P L : ℤ) (a : Bool×ℤ) : parityGlide P L a≠a := by
  intro he
  have h := congrArg Prod.fst he
  change (!a.1)=a.1 at h
  cases a.1 <;> simp at h

/-- Boundary control: at N=2, the integer phase has L=6, hence the left
boundary mark 2 reflects to the middle boundary mark 4, not the right. -/
theorem boundary_control :
    (2:ℤ) ≤ 2 ∧ phaseLength 2 false-2=4 ∧
    ¬ 2*(2:ℤ) < phaseLength 2 false-2 := by decide

#print axioms fractional_band_reflection
#print axioms integral_band_reflection
#print axioms transverse_not_parallel
#print axioms lifted_glide_square
#print axioms lifted_glide_card
#print axioms parityGlide_involution
#print axioms parityGlide_free
#print axioms boundary_control
end Tyler650.WindowSymmetry
