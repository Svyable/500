module

public import Mathlib.Tactic.FinCases
public import TwoCounts

@[expose] public section

namespace PrimeRota.Two.Four
open Equiv Matrix Finset ThreeMarks
abbrev J := Fin 4

def R : Fin 6 → J → Perm J :=
  ![![1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2],
    ![1, swap 0 2 * swap 1 3, swap 0 1 * swap 1 2 * swap 2 3, swap 0 3 * swap 1 3 * swap 2 3],
    ![1, swap 0 2 * swap 1 3, swap 0 3 * swap 1 3 * swap 2 3, swap 0 1 * swap 1 2 * swap 2 3],
    ![1, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2, swap 0 1 * swap 2 3],
    ![1, swap 0 2 * swap 1 3 * swap 2 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2 * swap 2 3],
    ![1, swap 0 2 * swap 1 3 * swap 2 3, swap 0 3 * swap 1 2 * swap 2 3, swap 0 1 * swap 2 3]]

def C : Fin 6 → J → Perm J :=
  ![![swap 1 2, swap 0 1 * swap 1 3 * swap 2 3, swap 0 2 * swap 1 2 * swap 2 3, swap 0 3],
    ![swap 1 2, swap 0 1 * swap 1 3, swap 0 2 * swap 1 2 * swap 2 3, swap 0 3 * swap 2 3],
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 3 * swap 2 3, swap 0 2 * swap 1 2, swap 0 3],
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 3, swap 0 2 * swap 1 2, swap 0 3 * swap 2 3],
    ![swap 1 2, swap 0 1 * swap 1 3 * swap 2 3, swap 0 2 * swap 2 3, swap 0 3 * swap 1 3],
    ![swap 1 2 * swap 2 3, swap 0 1 * swap 1 3, swap 0 2, swap 0 3 * swap 1 3 * swap 2 3]]

lemma fits : ∀ n i j, R n i j = C n j i := by decide

def L (n : Fin 6) : Latin J := ⟨R n,C n,fits n⟩

lemma pattern : ∀ n : Fin 6, R n 0 = 1 ∧ R n 1 0 = 2 ∧ R n 1 1 = 3 := by
  intro n
  fin_cases n <;> exact ⟨rfl,by decide,by decide⟩

lemma sign (n : Fin 6) : (L n).score = 1 := by
  fin_cases n <;> simp [L,Latin.score,sg,J,Fin.prod_univ_succ,R,C,
    Perm.sign_swap (by decide : (0:Fin 4) ≠ 1),
    Perm.sign_swap (by decide : (0:Fin 4) ≠ 2),
    Perm.sign_swap (by decide : (0:Fin 4) ≠ 3),
    Perm.sign_swap (by decide : (1:Fin 4) ≠ 2),
    Perm.sign_swap (by decide : (1:Fin 4) ≠ 3),
    Perm.sign_swap (by decide : (2:Fin 4) ≠ 3)]

lemma inj : Function.Injective L := by
  have e : ∀ n m, R n 1 2 = R m 1 2 → R n 2 0 = R m 2 0 → R n 2 1 = R m 2 1 → n=m := by
    decide
  intro n m h
  exact e n m (congrArg (fun l => l.row 1 2) h) (congrArg (fun l => l.row 2 0) h)
    (congrArg (fun l => l.row 2 1) h)


set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
lemma exhaust (T : Latin J) (f : T.row 0 = 1) (g : T.row 1 0 = 2) (h : T.row 1 1 = 3) :
    ∃ n, T = L n := by
  let a := T.row 1 2
  let b := T.row 1 3
  let c := T.row 2 0
  let d := T.row 2 1
  let e := T.row 2 2
  let f' := T.row 2 3
  have rn (r i j : J) (ne : i ≠ j) := (T.row r).injective.ne ne
  have cn (i j k : J) (ne : i ≠ j) : T.row i k ≠ T.row j k := by
    rw [T.agree,T.agree]
    exact (T.col k).injective.ne ne
  have check : ∀ a b : J, 2 ≠ a → 2 ≠ b → 3 ≠ a → 3 ≠ b → a ≠ b →
      ∀ c d : J, 0 ≠ c → 2 ≠ c → 1 ≠ d → 3 ≠ d → c ≠ d →
      ∀ e f' : J, 2 ≠ e → 3 ≠ f' → a ≠ e → b ≠ f' → c ≠ e → c ≠ f' → d ≠ e → d ≠ f' → e ≠ f' →
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 ∧ e = 3 ∧ f' = 2) ∨
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 2 ∧ e = 3 ∧ f' = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 0 ∧ e = 1 ∧ f' = 2) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2 ∧ e = 1 ∧ f' = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 3 ∧ f' = 2) ∨
      (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2 ∧ e = 0 ∧ f' = 1) := by decide +kernel
  have cases :
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 ∧ e = 3 ∧ f' = 2) ∨
      (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 2 ∧ e = 3 ∧ f' = 0) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 0 ∧ e = 1 ∧ f' = 2) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2 ∧ e = 1 ∧ f' = 0) ∨
      (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 3 ∧ f' = 2) ∨
      (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2 ∧ e = 0 ∧ f' = 1) := by
    have r101 := rn 1 0 1 (by decide)
    have r102 := rn 1 0 2 (by decide)
    have r103 := rn 1 0 3 (by decide)
    have r112 := rn 1 1 2 (by decide)
    have r113 := rn 1 1 3 (by decide)
    have r123 := rn 1 2 3 (by decide)
    have r201 := rn 2 0 1 (by decide)
    have r202 := rn 2 0 2 (by decide)
    have r203 := rn 2 0 3 (by decide)
    have r212 := rn 2 1 2 (by decide)
    have r213 := rn 2 1 3 (by decide)
    have r223 := rn 2 2 3 (by decide)
    have c010 := cn 0 1 0 (by decide)
    have c011 := cn 0 1 1 (by decide)
    have c012 := cn 0 1 2 (by decide)
    have c013 := cn 0 1 3 (by decide)
    have c020 := cn 0 2 0 (by decide)
    have c021 := cn 0 2 1 (by decide)
    have c022 := cn 0 2 2 (by decide)
    have c023 := cn 0 2 3 (by decide)
    have c120 := cn 1 2 0 (by decide)
    have c121 := cn 1 2 1 (by decide)
    have c122 := cn 1 2 2 (by decide)
    have c123 := cn 1 2 3 (by decide)
    simp only [f,g,h,Perm.one_apply] at *
    exact check a b r102 r103 r112 r113 r123 c d c020 c120 c021 c121 r201 e f'
      c022 c023 c122 c123 r202 r203 r212 r213 r223
  have unique (n : Fin 6) (x : T.row 1 = R n 1) (y : T.row 2 = R n 2) : T = L n := by
    apply Latin.byRow
    intro i j
    have r : ∀ k : J, k ≠ 3 → T.row k = (L n).row k := by
      intro k n3
      fin_cases k
      · exact f.trans (pattern n).1.symm
      · exact x
      · exact y
      · exact (n3 rfl).elim
    by_cases hi : i = 3
    · subst i
      obtain ⟨k,hk⟩ := ((L n).col j).surjective (T.row 3 j)
      rw [← (L n).agree] at hk
      have k3 : k = 3 := by
        by_contra v
        exact cn k 3 j v (by rwa [r k v])
      rwa [k3,eq_comm] at hk
    · rw [r i hi]
  rcases cases with ⟨u,v,w,z,p,q⟩|⟨u,v,w,z,p,q⟩|⟨u,v,w,z,p,q⟩|⟨u,v,w,z,p,q⟩|⟨u,v,w,z,p,q⟩|⟨u,v,w,z,p,q⟩
  · refine ⟨0,unique 0 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 0).2.1.symm
      · exact h.trans (pattern 0).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)
  · refine ⟨1,unique 1 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 1).2.1.symm
      · exact h.trans (pattern 1).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)
  · refine ⟨2,unique 2 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 2).2.1.symm
      · exact h.trans (pattern 2).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)
  · refine ⟨3,unique 3 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 3).2.1.symm
      · exact h.trans (pattern 3).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)
  · refine ⟨4,unique 4 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 4).2.1.symm
      · exact h.trans (pattern 4).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)
  · refine ⟨5,unique 5 (Equiv.ext ?_) (Equiv.ext ?_)⟩
    · intro k; fin_cases k
      · exact g.trans (pattern 5).2.1.symm
      · exact h.trans (pattern 5).2.2.symm
      · exact u.trans (by decide)
      · exact v.trans (by decide)
    · intro k; fin_cases k
      · exact w.trans (by decide)
      · exact z.trans (by decide)
      · exact p.trans (by decide)
      · exact q.trans (by decide)

end PrimeRota.Two.Four
