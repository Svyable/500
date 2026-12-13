module

public import OrderFour

@[expose] public section

namespace PrimeRota.Two.Four
open Equiv Finset ThreeMarks Latin
open scoped Classical

lemma order4 : W (0:J) 1 0 1 2 3 = 6 := by
  have eq : W (0:J) 1 0 1 2 3 = ∑ n, (L n).score := by
    unfold W mass
    symm
    refine Fintype.sum_of_injective L inj _ _ ?_ ?_
    · intro T h
      split
      · rename_i e
        obtain ⟨n,v⟩ := exhaust T e.1.1 e.1.2 e.2
        exact (h ⟨n,v.symm⟩).elim
      · rfl
    · intro n
      symm
      exact ite_eq_left ⟨⟨(pattern n).1,(pattern n).2.1⟩,(pattern n).2.2⟩
  rw [eq]
  simp [sign]

variable {I : Type} [Fintype I] [DecidableEq I]

def send {α β : Type} (f : α ≃ β) (T : Latin α) : Latin β where
  row i := f.permCongr (T.row (f.symm i))
  col j := f.permCongr (T.col (f.symm j))
  agree i j := by simp [permCongr_apply,T.agree]

def changeIndex (f : J ≃ I) : Latin J ≃ Latin I where
  toFun := send f
  invFun := send f.symm
  left_inv T := by apply Latin.byRow; intro i j; simp [send,permCongr_apply]
  right_inv T := by apply Latin.byRow; intro i j; simp [send,permCongr_apply]

lemma transport (f : J ≃ I) : W (f 0) (f 1) (f 0) (f 1) (f 2) (f 3) = 6 := by
  rw [← order4]
  unfold W mass
  symm
  refine Fintype.sum_equiv (changeIndex f) _ _ fun T => ?_
  have sg1 (p : Board J) : sg ℤ (fun i => f.permCongr (p (f.symm i))) = sg ℤ p := by
    simp only [sg,Perm.sign_permCongr]
    exact Equiv.prod_comp f.symm (fun j => (Perm.sign (p j) : ℤ))
  have z : (send f T).score = T.score := by
    simp only [score,send,sg1]
  have u : (send f T).row (f 0) = 1 ↔ T.row 0 = 1 := by
    change f.permCongr _ = _ ↔ _
    rw [f.symm_apply_apply]
    constructor
    · intro q
      exact f.permCongr.injective (q.trans (by ext; simp [permCongr_apply]))
    · intro q
      rw [q]; ext; simp [permCongr_apply]
  rw [show changeIndex f T = send f T from rfl]
  simp only [z,u]
  simp [send,permCongr_apply]

lemma pick (size : Fintype.card I = 4) (a b : I) (ab : a ≠ b) :
    ∃ f : J ≃ I, f 0 = a ∧ f 1 = b := by
  let f : J ≃ I := Fintype.equivOfCardEq (by simp [J,size])
  let g := f.trans (swap (f 0) a)
  have e : g 0 = a := by simp [g]
  have h : a ≠ g 1 := e ▸ g.injective.ne (by decide : (0:J) ≠ 1)
  exact ⟨g.trans (swap (g 1) b), by simp [e,swap_apply_of_ne_of_ne h ab],by simp⟩

end PrimeRota.Two.Four
