import Block

namespace PrimeRota.Ward
open Latin Finset Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 3500000

def turn (a b i j : I) (R : Board I) : Board I :=
  fun r => if r=a ∨ r=b then R r * swap i j else R r

omit [Fintype I] in
lemma twice (a b i j : I) (R : Board I) : turn a b i j (turn a b i j R) = R := by
  funext r
  by_cases h : r=a ∨ r=b <;> simp [turn,h,mul_assoc]

def turnPerm (a b i j : I) : Perm (Board I) :=
  ⟨turn a b i j,turn a b i j,twice a b i j,twice a b i j⟩

lemma sign_turn {a b : I} (ab : a ≠ b) (i j : I) (R : Board I) :
    sg ℤ (turn a b i j R) = sg ℤ R := by
  let s : ℤ := Perm.sign (swap i j)
  have sq : s * s = 1 := by
    change ((Perm.sign (swap i j) * Perm.sign (swap i j) : ℤˣ) : ℤ) = 1
    rw [← map_mul,swap_mul_self,map_one,Units.val_one]
  have e (r : I) : (Perm.sign (turn a b i j R r) : ℤ) =
      (Perm.sign (R r) : ℤ) * (if r=a then s else 1) * (if r=b then s else 1) := by
    by_cases ra : r=a
    · subst r; by_cases ij : i=j <;> simp [turn,ab,s,ij]
    by_cases rb : r=b
    · subst r; by_cases ij : i=j <;> simp [turn,ab.symm,s,ij]
    simp [turn,ra,rb]
  simp only [sg,Int.cast_id,e,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
  rw [mul_assoc,sq,mul_one]

def straight (a b i j x y z : I) (A B : Raw I) : Prop :=
  (∀ r c, A r c = B c r) ∧ A a i=x ∧ A a j=y ∧ A b i=y ∧ A b j=z

omit [Fintype I] [DecidableEq I] in
lemma align (a b i j x y z : I) :
    block a b i j y x z x z = straight a b i j x y z := by
  funext A B
  apply propext
  unfold block straight
  constructor
  · rintro ⟨e,f,g,h,u,v,w,t,out⟩
    refine ⟨?_,e,u,v,f⟩
    intro r c
    by_cases q : (r=a ∨ r=b) ∧ (c=i ∨ c=j)
    · grind
    · exact out r c q
  · rintro ⟨eq,e,u,v,f⟩
    exact ⟨e,f,by rw [← eq,e],by rw [← eq,f],u,v,by rw [← eq,v],by rw [← eq,u],
      fun r c _ => eq r c⟩

omit [Fintype I] in
lemma turn_block (a b i j : I) (x y z : I)
    (R C : Board I) :
    block a b i j y z x x z (arr R) (arr C) ↔
    block b a i j y x z x z (arr (turn a b i j R)) (arr (turn i j a b C)) := by
  have same (r c : I) (out : ¬ ((r=a ∨ r=b) ∧ (c=i ∨ c=j))) :
      arr (turn a b i j R) r c = R r c ∧ arr (turn i j a b C) c r = C c r := by
    simp only [arr,turn]
    split_ifs <;> simp only [Perm.mul_apply,swap_apply_def] <;> grind
  have ext : (∀ r c, ¬ ((r=b ∨ r=a) ∧ (c=i ∨ c=j)) →
      arr (turn a b i j R) r c = arr (turn i j a b C) c r) ↔
      (∀ r c, ¬ ((r=a ∨ r=b) ∧ (c=i ∨ c=j)) → arr R r c = arr C c r) := by
    constructor
    · intro h r c out
      have v := h r c (by grind)
      rw [(same r c out).1,(same r c out).2] at v
      exact v
    · intro h r c out
      have o : ¬ ((r=a ∨ r=b) ∧ (c=i ∨ c=j)) := by grind
      rw [(same r c o).1,(same r c o).2]
      exact h r c o
  unfold block
  rw [ext]
  simp only [arr,turn,or_true,true_or,ite_true,Perm.mul_apply,swap_apply_left,swap_apply_right]
  grind

theorem mixed {a b i j : I} (ab : a ≠ b) (ij : i ≠ j) (x y z : I) :
    test (block a b i j y z x x z) = test (straight b a i j x y z) := by
  rw [← align]
  unfold test
  refine Fintype.sum_equiv (turnPerm a b i j) _ _ fun R => ?_
  refine Fintype.sum_equiv (turnPerm i j a b) _ _ fun C => ?_
  change _ = if block b a i j y x z x z (arr (turn a b i j R)) (arr (turn i j a b C))
    then sg ℤ (turn a b i j R) * sg ℤ (turn i j a b C) else 0
  rw [sign_turn ab,sign_turn ij]
  simp only [turn_block a b i j]

end PrimeRota.Ward
