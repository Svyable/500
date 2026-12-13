module

public import Latin

@[expose] public section

namespace PrimeRota
open ThreeMarks Finset Matrix Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [CommRing K]

structure Site (I : Type) where
  a : I
  b : I
  c : I
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Site
variable (s : Site I)
abbrev Sq (I : Type) (K : Type*) := Matrix I I K
abbrev Trip (I : Type) := I × I × I

def mark (X Y Z : Sq I K) : Cells I K := fun i j =>
  if i = j then if i = s.a then X else if i = s.b then Y else if i = s.c then Z else 1
  else 1

def form (X Y Z : Sq I K) : K := placed (s.mark X Y Z)
def key (p : Board I) : Trip I := (p s.a s.a, p s.b s.b, p s.c s.c)

def value (X Y Z : Sq I K) (u v : Trip I) : K :=
  X u.1 v.1 * Y u.2.1 v.2.1 * Z u.2.2 v.2.2

def free (p q : Board I) (i j : I) : ℤ :=
  if i = j ∧ (i = s.a ∨ i = s.b ∨ i = s.c) then 1 else (1 : Sq I ℤ) (p i j) (q j i)

def wt (p q : Board I) : ℤ :=
  sg ℤ p * sg ℤ q * ∏ i, ∏ j, s.free p q i j

theorem eval (X Y Z : Sq I K) :
    s.form X Y Z = ∑ p : Board I, ∑ q : Board I,
      (s.wt p q : K) * value X Y Z (s.key p) (s.key q) := by
  rw [form,expand]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have h (i j : I) : s.mark X Y Z i j (p i j) (q j i) =
      (s.free p q i j : K) *
      (if i = s.a ∧ j = s.a then X (p s.a s.a) (q s.a s.a) else 1) *
      (if i = s.b ∧ j = s.b then Y (p s.b s.b) (q s.b s.b) else 1) *
      (if i = s.c ∧ j = s.c then Z (p s.c s.c) (q s.c s.c) else 1) := by
    by_cases e : i = j
    · subst j
      by_cases a : i = s.a
      · subst i; simp [mark,free,s.ab,s.ac]
      by_cases b : i = s.b
      · subst i; simp [mark,free,s.ab.symm,s.bc]
      by_cases c : i = s.c
      · subst i; simp [mark,free,s.ac.symm,s.bc.symm]
      simp [mark,free,a,b,c,Matrix.one_apply]
    · have k (x : I) : ¬(i=x ∧ j=x) := fun t => e (t.1.trans t.2.symm)
      simp [mark,free,e,k,Matrix.one_apply]
  have pr (a : I) (t : K) : (∏ i : I, ∏ j : I, if i=a ∧ j=a then t else 1) = t := by
    simp [ite_and]
  simp only [h,prod_mul_distrib,pr,wt,sg,Int.cast_mul,Int.cast_prod,Int.cast_id,key,value,mul_assoc]

def unitM (x : I × I) : Sq I ℤ :=
  of fun i j => if i = x.1 ∧ j = x.2 then 1 else 0

def T (x y z : I × I) : ℤ := s.form (unitM x) (unitM y) (unitM z)

theorem entry (u v : Trip I) :
    s.T (u.1,v.1) (u.2.1,v.2.1) (u.2.2,v.2.2) =
      ∑ p : Board I, ∑ q : Board I, if s.key p = u ∧ s.key q = v then s.wt p q else 0 := by
  rcases u with ⟨i,j,k⟩
  rcases v with ⟨a,b,c⟩
  rw [T,eval]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [value,key,unitM,of_apply,Prod.mk.injEq,Int.cast_id,mul_ite,mul_one,mul_zero]
  grind

theorem tensor (X Y Z : Sq I K) :
    s.form X Y Z = ∑ u : Trip I, ∑ v : Trip I,
      (s.T (u.1,v.1) (u.2.1,v.2.1) (u.2.2,v.2.2) : K) * value X Y Z u v := by
  rw [eval]
  simp only [entry,Int.cast_sum,sum_mul]
  conv_rhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm (f := fun u p => ∑ v : Trip I, ∑ q : Board I,
    ((if s.key p = u ∧ s.key q = v then s.wt p q else 0 : ℤ) : K) * value X Y Z u v)]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => arg 2; ext u; rw [sum_comm]
  rw [sum_comm (f := fun u q => ∑ v : Trip I,
    ((if s.key p = u ∧ s.key q = v then s.wt p q else 0 : ℤ) : K) * value X Y Z u v)]
  refine sum_congr rfl fun q _ => ?_
  simp [ite_and,ite_mul]

def reorder (r : Perm I) : Perm (Board I) where
  toFun p i := p (r i) * r
  invFun p i := p (r⁻¹ i) * r⁻¹
  left_inv p := by funext i; simp
  right_inv p := by funext i; simp

theorem relabel (he : Even (Fintype.card I)) (G : Cells I K) (r : Perm I) :
    placed (fun i j => G (r i) (r j)) = placed G := by
  have signs (p : Board I) : sg K (reorder r p) = sg K p := by
    have e : (((Perm.sign r : ℤ) : K) ^ Fintype.card I) = 1 := by
      simpa using congrArg (fun z : ℤ => (z : K)) (Latin.even_sign he r)
    change sg K (fun i => p (r i) * r) = _
    simp only [sg,map_mul,Units.val_mul,Int.cast_mul,prod_mul_distrib,prod_const,card_univ,e,mul_one]
    exact Equiv.prod_comp r (fun i => ((Perm.sign (p i) : ℤ) : K))
  rw [expand,expand]
  symm
  refine Fintype.sum_equiv (reorder r) _ _ fun p =>
    Fintype.sum_equiv (reorder r) _ _ fun q => ?_
  rw [signs,signs]
  congr 1
  symm
  refine Fintype.prod_equiv r _ _ fun i => Fintype.prod_equiv r _ _ fun j => ?_
  rfl

theorem swap12 (he : Even (Fintype.card I)) (X Y Z : Sq I K) :
    s.form X Y Z = s.form Y X Z := by
  unfold form
  rw [← relabel he (s.mark X Y Z) (swap s.a s.b)]
  congr 1
  funext i j
  simp only [mark, (swap s.a s.b).injective.eq_iff, swap_apply_eq_iff,swap_apply_left,
    swap_apply_right, swap_apply_of_ne_of_ne s.ac.symm s.bc.symm]
  have := s.ab
  grind

theorem swap23 (he : Even (Fintype.card I)) (X Y Z : Sq I K) :
    s.form X Y Z = s.form X Z Y := by
  unfold form
  rw [← relabel he (s.mark X Y Z) (swap s.b s.c)]
  congr 1
  funext i j
  simp only [mark,(swap s.b s.c).injective.eq_iff,swap_apply_eq_iff,swap_apply_left,
    swap_apply_right,swap_apply_of_ne_of_ne s.ab s.ac]
  have := s.bc
  grind

theorem slide (g X Y Z : Sq I ℤ) (ng : g.det ≠ 0) :
    s.form (g*X) (g*Y) (g*Z) = s.form (X*g) (Y*g) (Z*g) := by
  let A := s.mark (g*X) (g*Y) (g*Z)
  let B := s.mark (X*g) (Y*g) (Z*g)
  have eq (i j : I) : A i j * g = g * B i j := by
    simp only [A,B,mark]
    split_ifs <;> simp [Matrix.mul_assoc]
  have rc : placed (fun i j => A i j * g) = (∏ _i : I, g.det) * placed A := by
    have col' (p : Board I) (j : I) : col (fun i j => A i j * g) p j = gᵀ * col A p j := by
      ext x i
      simp [ThreeMarks.col,Matrix.mul_apply,mul_comm]
    rw [placed, placed, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [col',det_mul,det_transpose,prod_mul_distrib]
    ring
  apply mul_left_cancel₀ (show (∏ _i : I, g.det) ≠ 0 from prod_ne_zero_iff.mpr fun _ _ => ng)
  change (∏ _i : I, g.det) * placed A = (∏ _i : I, g.det) * placed B
  rw [← rc,← transfer (fun _ => g) B]
  exact congrArg placed (funext fun i => funext fun j => eq i j)

end Site
end PrimeRota
