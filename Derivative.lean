module

public import Form

@[expose] public section

namespace PrimeRota.Site
open Finset Matrix
variable {I : Type} [Fintype I] [DecidableEq I] (s : Site I)

def shear (i j : I) (t : ℤ) : Sq I ℤ := 1 + t • unitM (i,j)

lemma shear_ne (i j : I) (t : ℤ) (h : 0 < t) : (shear i j t).det ≠ 0 := by
  let A : Sq I ℤ := 1
  let v : I → ℤ := fun k => A k j + if k = i then t else 0
  have e : shear i j t = A.updateCol j (fun k => ∑ a, v a • A k a) := by
    ext x y
    by_cases hy : y = j
    · subst y
      simp [shear,unitM,A,v,Matrix.one_apply,mul_ite]
    · simp [shear,unitM,A,hy,Matrix.updateCol_ne]
  rw [e,det_updateCol_sum]
  simp [A,v,Matrix.one_apply]
  split <;> omega

lemma umul (i j a b : I) :
    unitM (i,j) * unitM (a,b) = if j = a then unitM (i,b) else 0 := by
  ext x y
  by_cases h : j = a
  · subst a
    simp [Matrix.mul_apply,unitM,ite_and,mul_ite]
    grind
  · simp [Matrix.mul_apply,unitM,ite_and,mul_ite,h,Ne.symm h]

set_option maxHeartbeats 800000 in
lemma coeff (X U Y V Z W : Sq I ℤ) :
    18 * s.form (X + (1:ℤ) • U) (Y + (1:ℤ) • V) (Z + (1:ℤ) • W) -
    9 * s.form (X + (2:ℤ) • U) (Y + (2:ℤ) • V) (Z + (2:ℤ) • W) +
    2 * s.form (X + (3:ℤ) • U) (Y + (3:ℤ) • V) (Z + (3:ℤ) • W) -
    11 * s.form X Y Z = 6 * (s.form U Y Z + s.form X V Z + s.form X Y W) := by
  simp only [eval, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [value,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma first (i j : I) (X Y Z : Sq I ℤ) :
    s.form (unitM (i,j)*X) Y Z + s.form X (unitM (i,j)*Y) Z + s.form X Y (unitM (i,j)*Z) =
    s.form (X*unitM (i,j)) Y Z + s.form X (Y*unitM (i,j)) Z + s.form X Y (Z*unitM (i,j)) := by
  have eq (t : ℤ) (h : 0 < t) := s.slide _ X Y Z (shear_ne i j t h)
  simp only [shear,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm] at eq
  apply mul_left_cancel₀ (show (6:ℤ) ≠ 0 by decide)
  rw [← coeff, ← coeff, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)]

def bracket {R : Type*} [AddGroup R] (i j a b : I) (g : I × I → R) : R :=
  (if j = a then g (i,b) else 0) - (if b = i then g (a,j) else 0)

lemma inf (i j a b c d e f : I) :
    bracket i j a b (fun X => s.T X (c,d) (e,f)) +
    bracket i j c d (fun Y => s.T (a,b) Y (e,f)) +
    bracket i j e f (fun Z => s.T (a,b) (c,d) Z) = 0 := by
  have eq := s.first i j (unitM (a,b)) (unitM (c,d)) (unitM (e,f))
  have l (X Y : Sq I ℤ) : s.form 0 X Y = 0 := by simp [eval,value]
  have m (X Y : Sq I ℤ) : s.form X 0 Y = 0 := by simp [eval,value]
  have r (X Y : Sq I ℤ) : s.form X Y 0 = 0 := by simp [eval,value]
  simp only [umul,apply_ite (s.form _ _),ite_apply,apply_ite (s.form _),apply_ite s.form,
    l,m,r] at eq
  unfold bracket T
  rw [sub_add_sub_comm,sub_add_sub_comm,eq,sub_self]

def Balanced (i j k a b c : I) :=
  (a=i ∧ b=j ∧ c=k) ∨ (a=j ∧ b=i ∧ c=k) ∨ (a=k ∧ b=j ∧ c=i) ∨
  (a=i ∧ b=k ∧ c=j) ∨ (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j)

def occ (x y : I) : ℤ := if x = y then 1 else 0

omit [Fintype I] in
lemma single_br (i a b : I) (g : I × I → ℤ) :
    bracket i i a b g = (occ i a - occ i b) * g (a,b) := by
  unfold bracket occ
  split_ifs <;> subst_vars <;> simp_all

omit [Fintype I] in
lemma pair_match (j k b c : I)
    (h : ∀ x, occ x j + occ x k = occ x b + occ x c) :
    (b=j ∧ c=k) ∨ (b=k ∧ c=j) := by
  have u := h j
  have v := h k
  have w := h b
  unfold occ at u v w
  grind

lemma support (i j k a b c : I) (ne : s.T (i,a) (j,b) (k,c) ≠ 0) :
    Balanced i j k a b c := by
  have h (x : I) : occ x i + occ x j + occ x k = occ x a + occ x b + occ x c := by
    have r := s.inf x x i a j b k c
    simp only [single_br,← add_mul] at r
    have z := (mul_eq_zero.mp r).resolve_right ne
    omega
  have e := h i
  have m : i = a ∨ i = b ∨ i = c := by unfold occ at e; grind
  unfold Balanced
  rcases m with rfl | rfl | rfl
  · have t := pair_match j k b c (fun x => by specialize h x; omega)
    grind
  · have t := pair_match j k a c (fun x => by specialize h x; omega)
    grind
  · have t := pair_match j k a b (fun x => by specialize h x; omega)
    grind

end PrimeRota.Site
