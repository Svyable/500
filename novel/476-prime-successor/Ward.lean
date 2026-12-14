import Latin

/-! A one-cell variation of a pair of alternating sums. -/
namespace PrimeRota.Ward
open Latin Finset Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 2000000

abbrev Raw (I : Type) := I → I → I

def arr (R : Board I) : Raw I := fun r c => R r c

def put (A : Raw I) (i j v : I) : Raw I :=
  fun r c => if r=i ∧ c=j then v else A r c

def act (i x z : I) (R : Board I) : Board I :=
  fun r => if r=i then swap x z * R r else R r

omit [Fintype I] in
lemma act_twice (i x z : I) (R : Board I) : act i x z (act i x z R) = R := by
  funext r
  by_cases h : r=i <;> simp [act,h,← mul_assoc]

def op (i x z : I) : Perm (Board I) :=
  ⟨act i x z,act i x z,act_twice i x z,act_twice i x z⟩

lemma sign_act (i : I) {x z : I} (xz : x ≠ z) (R : Board I) :
    sg ℤ (act i x z R) = -sg ℤ R := by
  have e (r : I) : (Perm.sign (act i x z R r) : ℤ) =
      (if r=i then (-1:ℤ) else 1) * (Perm.sign (R r) : ℤ) := by
    by_cases h : r=i <;> simp [act,h,Perm.sign_swap xz]
  simp only [sg,Int.cast_id,e,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,neg_one_mul]

omit [Fintype I] in
lemma erased (R : Board I) (i x z : I) :
    put (arr (act i x z R)) i ((act i x z R i).symm z) x =
    put (arr R) i ((R i).symm z) x := by
  funext r c
  by_cases h : r=i
  · subst r
    have e : (act i x z R i).symm z = (R i).symm x := by
      apply (act i x z R i).symm_apply_eq.mpr
      simp [act]
    rw [e]
    simp only [put,arr,act,ite_true,true_and,Perm.mul_apply,swap_apply_def,
      Equiv.eq_symm_apply]
    split_ifs <;> simp_all
  · simp [arr,put,h,act]

noncomputable def variation (F : Raw I → ℤ) (R : Board I) (i j x z : I) : ℤ :=
  if R i j = z then F (put (arr R) i j x) else 0

lemma ward (F : Raw I → ℤ) {x z : I} (xz : x ≠ z) :
    (∑ R : Board I, sg ℤ R * ∑ i, ∑ j, variation F R i j x z) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  let f := fun R : Board I => sg ℤ R * F (put (arr R) i ((R i).symm z) x)
  have s (R : Board I) : (∑ j, sg ℤ R * variation F R i j x z) = f R := by
    rw [sum_eq_single ((R i).symm z)]
    · simp [variation,f]
    · intro j _ ne
      simp [variation,show R i j ≠ z from fun e => ne ((R i).eq_symm_apply.mpr e)]
    · simp
  simp only [s]
  have e (R : Board I) : f (op i x z R) = -f R := by
    change f (act i x z R) = _
    unfold f
    rw [erased,sign_act i xz,neg_mul]
  have eq := Equiv.sum_comp (op i x z) f
  simp only [e,sum_neg_distrib] at eq
  omega

noncomputable def test (P : Raw I → Raw I → Prop) : ℤ :=
  ∑ R : Board I, ∑ C : Board I, if P (arr R) (arr C) then sg ℤ R * sg ℤ C else 0

def left (P : Raw I → Raw I → Prop) (x z i j : I) (A B : Raw I) : Prop :=
  A i j = z ∧ P (put A i j x) B

def right (P : Raw I → Raw I → Prop) (x z i j : I) (A B : Raw I) : Prop :=
  B j i = x ∧ P A (put B j i z)

lemma balance (P : Raw I → Raw I → Prop) {x z : I} (xz : x ≠ z) :
    (∑ i, ∑ j, test (left P x z i j)) = ∑ i, ∑ j, test (right P x z i j) := by
  have vanish (Q : Raw I → Raw I → Prop) {u v : I} (uv : u ≠ v) :
      (∑ i, ∑ j, test (left Q u v i j)) = 0 := by
    unfold test
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [sum_comm]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    apply sum_eq_zero
    intro C _
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    have w := congrArg (fun t : ℤ => t * sg ℤ C)
      (ward (fun A => if Q A (arr C) then 1 else 0) uv)
    simp only [mul_sum,sum_mul,zero_mul] at w
    refine Eq.trans ?_ w
    refine sum_congr rfl fun R _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold variation left
    by_cases e : R i j = v <;> by_cases t : Q (put (arr R) i j u) (arr C) <;> simp [e,t,show arr R i j = R i j from rfl]
  rw [vanish P xz,← vanish (fun B A => P A B) xz.symm,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold test
  rw [sum_comm]
  refine sum_congr rfl fun R _ => sum_congr rfl fun C _ => ?_
  unfold left right
  split_ifs <;> simp_all [mul_comm]

end PrimeRota.Ward
#print axioms PrimeRota.Ward.balance
