import Quadratic

/-! The integer intercalate identity implies the full quadratic veto budget.
No cancellation by the characteristic is used in the normalization. -/
namespace PrimeRota.Two
open Latin Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1200000

def corner (a b i j x y : I) (L : Latin I) : Prop :=
  (L.row b i = L.row a j ∧ L.row a i = x) ∧ L.row a j = y

/-- Signed mass of the pattern x y / y z without normalizing row a. -/
noncomputable def markedMass (a b i j x y z : I) : ℤ :=
  mass (fun L : Latin I => corner a b i j x y L ∧ L.row b j = z)

def IntercalateLaw (a b i j : I) : Prop :=
  ∀ x y z : I, x ≠ y → x ≠ z → y ≠ z →
    markedMass a b i j x y x = 2 * markedMass a b i j x y z

lemma intercalate_sum {a b i j : I} (ab : a ≠ b) (ij : i ≠ j)
    (law : IntercalateLaw a b i j) (x y : I) :
    2 * mass (corner a b i j x y) =
    (Fintype.card I : ℤ) * markedMass a b i j x y x := by
  by_cases xy : x = y
  · have no (L : Latin I) : ¬ corner a b i j x y L := by
      rintro ⟨⟨_,e⟩,f⟩
      exact ij ((L.row a).injective (e.trans (xy.trans f.symm)))
    unfold markedMass
    rw [impossible _ no,impossible _ (fun L h => no L h.1),mul_zero,mul_zero]
  let q := markedMass a b i j x y
  have zy : q y = 0 := by
    apply impossible
    rintro L ⟨h,e⟩
    exact ab ((L.col j).injective (by rw [← L.agree,← L.agree,h.2,e]))
  have val (z : I) : 2*q z = q x + (if z=x then q x else 0) -
      (if z=y then q x else 0) := by
    by_cases zx : z=x
    · subst z; simp [xy,two_mul]
    by_cases ey : z=y
    · subst z; simp [zy,zx]
    rw [ite_eq_right zx,ite_eq_right ey,add_zero,sub_zero]
    exact (law x y z xy (Ne.symm zx) (Ne.symm ey)).symm
  rw [marginal (corner a b i j x y) (fun L => L.row b j)]
  change 2 * (∑ z, q z) = _ * q x
  simp only [mul_sum,val,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true,add_sub_cancel_right]

/-- Remove the condition on the first row over the integers. -/
lemma unpin (a : I) (he : Even (Fintype.card I)) (P : Latin I → Prop)
    (sym : ∀ (L : Latin I) (t : Perm I), P L ↔ P (L.move 1 1 t)) :
    mass P = (Fintype.card (Perm I) : ℤ) * mass (fun L => P L ∧ L.row a = 1) := by
  have same (r : Perm I) :
      mass (fun L => P L ∧ L.row a = r) = mass (fun L => P L ∧ L.row a = 1) := by
    apply mass_equiv he 1 1 r⁻¹
    intro L
    rw [← sym]
    simp only [move,Perm.one_apply,mul_one,inv_mul_eq_one]
    exact and_congr_right fun _ => eq_comm
  rw [marginal P (fun L => L.row a)]
  simp only [same,sum_const,card_univ,nsmul_eq_mul]

theorem swap_balance {a b i j : I} (he : Even (Fintype.card I))
    (ab : a ≠ b) (ij : i ≠ j) (law : IntercalateLaw a b i j) :
    (Fintype.card I : ℤ) * W a b i j j i = 2 * M a b i j := by
  let P := fun L : Latin I => L.row b i = L.row a j
  let Q := fun L : Latin I => P L ∧ L.row b j = L.row a i
  have ps (L : Latin I) (t : Perm I) : P L ↔ P (L.move 1 1 t) := by
    simp only [P,move,Perm.one_apply,mul_one,Perm.mul_apply,t.injective.eq_iff]
  have qs (L : Latin I) (t : Perm I) : Q L ↔ Q (L.move 1 1 t) := by
    simp only [Q,P,move,Perm.one_apply,mul_one,Perm.mul_apply,t.injective.eq_iff]
  have mp : mass P = (Fintype.card (Perm I) : ℤ) * M a b i j := by
    rw [unpin (a := a) he P ps]
    unfold M
    congr 2
    funext L
    by_cases r : L.row a = 1 <;> simp [P,r]
  have mq : mass Q = (Fintype.card (Perm I) : ℤ) * W a b i j j i := by
    rw [unpin (a := a) he Q qs]
    unfold W
    congr 2
    funext L
    by_cases r : L.row a = 1 <;> simp [Q,P,r]
  have split (R : Latin I → Prop) :
      mass R = ∑ x, ∑ y, mass (fun L => (R L ∧ L.row a i = x) ∧ L.row a j = y) := by
    rw [marginal R (fun L => L.row a i)]
    refine sum_congr rfl fun x _ => ?_
    exact marginal _ (fun L => L.row a j)
  have eq : 2 * mass P = (Fintype.card I : ℤ) * mass Q := by
    rw [split P,split Q]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show (fun L : Latin I => (P L ∧ L.row a i = x) ∧ L.row a j = y) =
      corner a b i j x y from rfl,intercalate_sum ab ij law]
    unfold markedMass
    congr 2
    funext L
    unfold Q corner P
    apply propext
    grind
  rw [mp,mq] at eq
  have nz : (Fintype.card (Perm I) : ℤ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ nz
  linear_combination -eq

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

theorem veto_of_intercalate (h : 2 < p) {a b : D} (ab : a ≠ b)
    (law : IntercalateLaw a b a b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p*((p+1)/2)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  refine quadratic_veto h ab A B ha hb ?_ ban small
  have v := congrArg (fun z : ℤ => (z:K)) (swap_balance (even_size h) ab ab law)
  simpa [ZMod.card] using v

end PrimeRota.Two
#print axioms PrimeRota.Two.intercalate_sum
#print axioms PrimeRota.Two.unpin
#print axioms PrimeRota.Two.swap_balance
#print axioms PrimeRota.Two.veto_of_intercalate
