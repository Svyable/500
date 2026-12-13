module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A separate rank-three argument over every field, including characteristic two. -/
namespace PrimeRota.Three
open Matrix Equiv Finset Module
local notation "J" => Fin 3
abbrev Mat (K : Type*) := Matrix J J K
variable {K : Type*} [Field K] (B C : Mat K)

def cross (i j k : J) : K :=
  B j (i+1) * C k (i+2) - B j (i+2) * C k (i+1)

def good : Prop := ∃ b c : Perm J, ∀ i, cross B C i (b i) (c i) ≠ 0

def normals (b : Perm J) : Mat K :=
  !![0, -B (b 0) 2, B (b 0) 1;
     B (b 1) 2, 0, -B (b 1) 0;
     -B (b 2) 1, B (b 2) 0, 0]

lemma dot (b : Perm J) (i k : J) :
    (C * (normals B b)ᵀ) k i = cross B C i (b i) k := by
  fin_cases i <;> simp [normals,Matrix.mul_apply,Fin.sum_univ_succ,cross] <;> ring

lemma obstruction (hC : C.det ≠ 0) (h : ¬ good B C) (b : Perm J) :
    B (b 0) 1 * B (b 1) 2 * B (b 2) 0 = B (b 0) 2 * B (b 1) 0 * B (b 2) 1 := by
  have z : (C * (normals B b)ᵀ).det = 0 := by
    rw [det_apply']
    refine sum_eq_zero fun c _ => ?_
    have e : ¬∀ i, cross B C i (b i) (c i) ≠ 0 := fun g => h ⟨b,c,g⟩
    obtain ⟨i,q⟩ := not_forall.mp e
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ i) ((dot B C b i (c i)).trans (not_not.mp q))
  rw [det_mul,det_transpose] at z
  have n := (mul_eq_zero.mp z).resolve_left hC
  simp [normals,Matrix.det_fin_three] at n
  grind

lemma product_eq (hC : C.det ≠ 0) (h : ¬ good B C) (i j : J) :
    B j i * cross B B i (j+1) (j+2) = B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 := by
  have a := obstruction B C hC h 1
  have b := obstruction B C hC h (Equiv.addRight (1:J))
  have c := obstruction B C hC h (swap (0:J) 1)
  have d := obstruction B C hC h (swap (1:J) 2)
  simp at a b c d
  fin_cases i <;> fin_cases j <;> simp [cross] <;> grind


lemma minor_ne (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : ¬ good B C)
    (i j k : J) (ne : j ≠ k) : cross B B i j k ≠ 0 := by
  have nz (u : J) : cross B B i (u+1) (u+2) ≠ 0 := by
    intro e
    have z := product_eq B C hC h i u
    rw [e,mul_zero] at z
    have q (v : J) : B v 0 * cross B B 0 (v+1) (v+2) = 0 :=
      (product_eq B C hC h 0 v).trans z.symm
    apply hB
    have a := q 0
    have b := q 1
    have c := q 2
    simp [cross] at a b c
    rw [Matrix.det_fin_three]
    grind
  have alt : ∀ a b : J, a ≠ b → ∃ u : J,
      (a = u+1 ∧ b = u+2) ∨ (a = u+2 ∧ b = u+1) := by decide
  obtain ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := alt j k ne
  · exact nz u
  · rw [show cross B B i (u+2) (u+1) = -cross B B i (u+1) (u+2) by unfold cross; ring]
    exact neg_ne_zero.mpr (nz u)

lemma flip (i j k : J) : cross C B i k j = -cross B C i j k := by
  unfold cross
  ring

lemma reverse (h : ¬good B C) : ¬good C B := by
  rintro ⟨b,c,r⟩
  apply h
  refine ⟨c,b,fun i => ?_⟩
  rw [flip C B]
  exact neg_ne_zero.mpr (r i)

lemma unique (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : ¬good B C)
    (i j k l : J) (x : cross B C i j k = 0) (y : cross B C i j l = 0) : k = l := by
  by_contra ne
  have m := minor_ne C B hC hB (reverse B C h) i k l ne
  have a : B j (i+1) * cross C C i k l = 0 := by
    calc
      _ = C k (i+1) * cross B C i j l - C l (i+1) * cross B C i j k := by unfold cross; ring
      _ = 0 := by rw [x,y]; ring
  have b : B j (i+2) * cross C C i k l = 0 := by
    calc
      _ = C k (i+2) * cross B C i j l - C l (i+2) * cross B C i j k := by unfold cross; ring
      _ = 0 := by rw [x,y]; ring
  apply minor_ne B C hB hC h i j (j+1) (by simp)
  simp [cross,(mul_eq_zero.mp a).resolve_right m,(mul_eq_zero.mp b).resolve_right m]


/-- In a three by three table with at most one forbidden cell per row,
failure of all six transversals forces a common forbidden column. -/
lemma common (A : J → J → K) (u : ∀ i k l, A i k = 0 → A i l = 0 → k = l)
    (h : ∀ c : Perm J, ¬∀ i, A i (c i) ≠ 0) :
    ∃ k, A 0 k = 0 ∧ A 1 k = 0 := by
  have ban (c : Perm J) : A 0 (c 0) = 0 ∨ A 1 (c 1) = 0 ∨ A 2 (c 2) = 0 := by
    by_contra! e
    apply h c
    intro i
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  have p := ban 1
  have q := ban (Equiv.addRight (1:J))
  have r := ban (Equiv.addRight (2:J))
  have x := ban (swap (0:J) 1)
  have y := ban (swap (0:J) 2)
  have z := ban (swap (1:J) 2)
  simp at p q r x y z
  by_contra! t
  grind

theorem exists_good (hB : B.det ≠ 0) (hC : C.det ≠ 0) : good B C := by
  by_contra h
  have pair (b : Perm J) := common (fun i k => cross B C i (b i) k)
    (fun i => unique B C hB hC h i (b i)) (fun c t => h ⟨b,c,t⟩)
  obtain ⟨k,x,y⟩ := pair 1
  obtain ⟨l,v,w⟩ := pair (swap (1:J) 2)
  simp at x y v w
  have eq := unique B C hB hC h 0 0 k l x v
  subst l
  have ne : (1:J) ≠ 2 := by decide
  apply ne
  apply unique C B hC hB (reverse B C h) 1 k
  · rw [flip B C,y,neg_zero]
  · rw [flip B C,w,neg_zero]


variable {V : Type*} [AddCommGroup V] [Module K V]

theorem rank_three (b : J → Basis J K V) :
    ∃ σ : J → Perm J, ∀ j, LinearIndependent K fun i => b i (σ i j) := by
  let e := (b 0).equivFun
  let M : J → Mat K := fun i => Matrix.of fun j k => e (b i j) k
  have hb (i : J) : (M i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact (b i).linearIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨r,s,h⟩ := exists_good _ _ (hb 1) (hb 2)
  let σ : J → Perm J := ![1,r,s]
  refine ⟨σ,fun j => ?_⟩
  let N : Mat K := Matrix.of fun i k => e (b i (σ i j)) k
  have row (k : J) : N 0 k = if j = k then 1 else 0 := by
    change (b 0).equivFun (b 0 j) k = _
    simp
  have row1 (k : J) : N 1 k = M 1 (r j) k := rfl
  have row2 (k : J) : N 2 k = M 2 (s j) k := rfl
  have val : N.det = cross (M 1) (M 2) j (r j) (s j) := by
    rw [Matrix.det_fin_three]
    simp only [row,row1,row2]
    fin_cases j <;> simp [cross]; ring
  have li : LinearIndependent K (fun i => e (b i (σ i j))) := by
    change LinearIndependent K N.row
    rw [linearIndependent_row_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,val]
    exact h j
  have g := li.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using g

end PrimeRota.Three
