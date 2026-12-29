/- Copyright 2026 Sven Hardy Benson. AI-assisted. SPDX-License-Identifier: Apache-2.0 -/
module
public import SharpCore
@[expose] public section
namespace Erdos539Sharp
noncomputable section
open scoped Classical
def fuse (a b : ℝ) := (a+b)/(1+a+b)

def splits (d : ℕ) := (Finset.Ico 1 d).attach

lemma splits_ne {d : ℕ} (h : 1<d) : (splits d).Nonempty :=
  ⟨⟨1,Finset.mem_Ico.mpr ⟨le_rfl,h⟩⟩,Finset.mem_attach _ _⟩

def rate (d : ℕ) : ℝ :=
  if h : 1<d then (splits d).inf' (splits_ne h) fun i =>
    fuse (rate i.val) (rate (d-i.val))
  else 1
termination_by d
decreasing_by
  all_goals have := Finset.mem_Ico.mp i.property; omega

lemma rate_split {d : ℕ} (h : 1<d) :
    ∃ p q : ℕ, 0<p ∧ 0<q ∧ p+q=d ∧ rate d = fuse (rate p) (rate q) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (splits_ne h)
    (fun i => fuse (rate i.val) (rate (d-i.val)))
  have := Finset.mem_Ico.mp i.property
  refine ⟨i.val,d-i.val,by omega,by omega,by omega,?_⟩
  rw [rate, dite_eq_left h]
  exact hi

lemma rate_le {p q d : ℕ} (hp : 0<p) (hq : 0<q) (hd : p+q=d) :
    rate d ≤ fuse (rate p) (rate q) := by
  have h : 1<d := by omega
  let i : ↥(Finset.Ico 1 d) := ⟨p,Finset.mem_Ico.mpr (by omega)⟩
  rw [rate,dite_eq_left h]
  have hi := Finset.inf'_le (s:=splits d)
    (fun i => fuse (rate i.val) (rate (d-i.val))) (Finset.mem_attach _ i)
  change _ ≤ fuse (rate p) (rate (d-p)) at hi
  rwa [show d-p=q by omega] at hi

lemma rate_range (d : ℕ) : 1/2 < rate d ∧ rate d ≤ 1 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : 1<d
    · obtain ⟨p,q,hp,hq,hd,he⟩ := rate_split h
      have ha := (ih p (by omega)).1
      have hb := (ih q (by omega)).1
      have ht : 0 < 1+rate p+rate q := by linarith
      rw [he,fuse,lt_div_iff₀ ht,div_le_iff₀ ht]
      constructor <;> linarith
    · rw [rate,dite_eq_right h]
      norm_num
end
end Erdos539Sharp
