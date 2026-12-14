import Light

/-! The local three-position calculation for the sparse-support argument.
All values are in the ground field. Counts are divided by the nonzero
one-position mass M. The two repeated columns have entries (1,1,1) and
inverse entries (d,d,d). The distinguished column and inverse row are free.
-/
namespace PrimeRota.Two
open Finset Matrix
set_option maxHeartbeats 5000000
variable {K : Type*} [Field K]

private def det3 (a b c : K × K × K) : K :=
  a.1 * (b.2.1*c.2.2 - b.2.2*c.2.1) -
    a.2.1 * (b.1*c.2.2 - b.2.2*c.1) + a.2.2 * (b.1*c.2.1 - b.2.1*c.1)

private def lumps (d a b c r v z k : K) : F → K × K × K :=
  ![(r*v,r*z,r*k), (d,d,d), (d,d,d),
    (a-r*v-2*d,b-r*z-2*d,c-r*k-2*d)]

/-- The four classes are the distinguished slot, the repeated slots, and
the complement. The latter has row sum given by the identity less the
three selected contributions. -/
def patch (d o u w h v z k : K) : K :=
  let H := table o (2*o-d) (2*d-1) (6*o-7*d+1) (12*o-18*d+3)
  ∑ i, ∑ j, ∑ l, H i j l *
    det3 (lumps d 1 0 0 u v z k i) (lumps d 0 1 0 w v z k j)
      (lumps d 0 0 1 h v z k l)

/-- Evaluation from the same five-class table used by the full score. -/
theorem patch_formula (d o u w h v z k : K) :
    patch d o u w h v z k =
      (1+2*d)*o - 4*d^2 + (2*d^2-o)*u*v +
      (-5*d^2+2*d*o+o)*(w*z+h*k) + (4*d^2-2*d*o-d)*(h*z+k*w) +
      d^2*(v*(w+h)-u*(k+z)) := by
  simp [patch,table,F,Fin.sum_univ_succ,lumps,det3]
  ring

theorem patch_base (d o : K) :
    patch d o 1 1 1 d d d = (1+3*d)*o-6*d^2 := by
  rw [patch_formula]
  ring

/-- A distinguishable sign in one slot and two repeated slots force d=1. -/
theorem patch_sign {d o : K} (two : (2:K) ≠ 0) (nz : d ≠ 0)
    (base : patch d o 1 1 1 d d d = 0)
    (away : patch d o 1 (-1) 1 d (-d) d = 0) : d = 1 := by
  rw [patch_base] at base
  rw [patch_formula] at away
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two two) (pow_ne_zero 2 nz))
  linear_combination (8*d^2+3*d+1) * base - (1+3*d) * away

/-- Both sign patterns for the two ordinary labels, with d=1. -/
theorem patch_flat {o u v : K} (two : (2:K) ≠ 0)
    (base : patch 1 o 1 1 1 1 1 1 = 0) (s : K) (sg : s = 1 ∨ s = -1)
    (home : patch 1 o u s 1 v s 1 = 0)
    (away : patch 1 o s u 1 s v 1 = 0) :
    u*v = 1 ∧ (u = 1 ∨ u = -1) := by
  rw [patch_base] at base
  have eq : 2*o = 3 := by
    apply mul_left_cancel₀ two
    linear_combination base
  rw [patch_formula] at home away
  have hh : u*v = 1 ∧ v = u := by
    rcases sg with rfl|rfl
    · have f : u*v - 4*u + 4*v - 1 = 0 := by
        linear_combination 2*home - (5-u*v)*eq
      have g : u*v - 2*u + 2*v - 1 = 0 := by
        linear_combination -2*away + (5-2*u+3*u*v-2*v)*eq
      constructor
      · linear_combination 2*g - f
      · apply mul_left_cancel₀ two
        linear_combination f - g
    · have f : u*v - 1 = 0 := by
        linear_combination 2*home - (13-u*v)*eq
      have g : u*v + 2*u - 2*v - 1 = 0 := by
        linear_combination -2*away + (2*u*v-2*u-2*v+4+u*v+1)*eq
      constructor
      · linear_combination f
      · apply mul_left_cancel₀ two
        linear_combination f - g
  have prod := hh.1
  rw [hh.2,← pow_two] at prod
  exact ⟨hh.1,sq_eq_one_iff.mp prod⟩

/-- The directed two-slot mask in the order with the ordinary label first. -/
def oppositeMask (d u v : K) : K :=
  -4*d - (-4*d)*(d+d) + (2-4*d)*(u*v+d) +
    (-4*d)*(d*d-d*v-u*v*d+u*d*d)

/-- The one-corner system has exactly one possible exceptional branch. -/
theorem patch_corner {d o u v : K} (two : (2:K) ≠ 0) (nz : d ≠ 0)
    (nd : d ≠ 1) (base : patch d o 1 1 1 d d d = 0)
    (home : patch d o u 1 1 v d d = 0)
    (away : patch d o 1 u 1 d v d = 0) (rev : oppositeMask d u v = 0) :
    (u = 1 ∧ v = d) ∨ (d = -1 ∧ 2*u = 1 ∧ 3*v = -4) := by
  have away' := away
  rw [patch_base] at base
  rw [patch_formula] at home away
  unfold oppositeMask at rev
  have f : (3*d-2)*(u*v-d)+(3*d+1)*(v-d*u) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero two (pow_ne_zero 2 nz))
    linear_combination (1+3*d)*home - (4*d-u*v+1)*base
  have g : (2*d^2-2*d+1)*(u*v-d)+2*d^2*(v-d*u) = 0 := by
    apply mul_left_cancel₀ two
    linear_combination rev
  by_cases e : d+1 = 0
  · have ed : d = -1 := by linear_combination e
    subst d
    have r : o = -3 := by
      apply mul_left_cancel₀ two
      linear_combination -base
    subst o
    have a : u*v+v+2 = 0 := by
      apply mul_left_cancel₀ two
      linear_combination -away
    have b : 2*u-3*v-5 = 0 := by linear_combination -f - 5*a
    have c : (u-1)*(2*u-1) = 0 := by linear_combination 3*a+(u+1)*b
    rcases mul_eq_zero.mp c with m|m
    · left
      exact ⟨sub_eq_zero.mp m,by
        apply mul_left_cancel₀ two
        linear_combination a - v*m⟩
    right
    exact ⟨rfl,sub_eq_zero.mp m,by linear_combination m - b⟩
  have t : u*v = d := by
    apply mul_left_cancel₀ e
    linear_combination (3*d+1)*g - 2*d^2*f
  have s : v = d*u := by
    apply mul_left_cancel₀ (mul_ne_zero two (pow_ne_zero 2 nz))
    linear_combination g - (2*d^2-2*d+1)*t
  have sq : u^2 = 1 := by
    apply mul_left_cancel₀ nz
    linear_combination t - u*s
  rcases sq_eq_one_iff.mp sq with m|m
  · exact .inl ⟨m,by rw [s,m,mul_one]⟩
  exfalso
  apply nd
  refine patch_sign two nz (by rw [patch_base]; exact base) ?_
  rwa [m,show v = -d by rw [s,m,mul_neg_one]] at away'

/-- Two exceptional entries in the same column cannot coexist. -/
theorem patch_double {o u w v z : K} (two : (2:K) ≠ 0)
    (base : patch (-1) o 1 1 1 (-1) (-1) (-1) = 0)
    (hu : 2*u = 1) (hw : 2*w = 1) (hv : 3*v = -4) (hz : 3*z = -4)
    (miss : patch (-1) o 1 u w (-1) v z = 0) : False := by
  rw [patch_base] at base
  have r : o = -3 := by
    apply mul_left_cancel₀ two
    linear_combination -base
  subst o
  rw [patch_formula] at miss
  have e : u = w := mul_left_cancel₀ two (hu.trans hw.symm)
  subst w
  have f : (2:K) = 0 := by
    linear_combination -6*miss - (6*u+2)*hv - (6*u+2)*hz + 18*hu
  exact two f

end PrimeRota.Two
#print axioms PrimeRota.Two.patch_formula
#print axioms PrimeRota.Two.patch_base
#print axioms PrimeRota.Two.patch_sign
#print axioms PrimeRota.Two.patch_flat
#print axioms PrimeRota.Two.patch_corner
#print axioms PrimeRota.Two.patch_double
