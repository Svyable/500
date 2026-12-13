import Form
import Diagonal

namespace PrimeRota.Site
open ThreeMarks Finset Matrix
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] (s : Site I)

theorem diagonal (x y z : I) :
    s.T (x,x) (y,y) (z,z) = three s.a s.b s.c x y z := by
  let u : Trip I := (x,y,z)
  let P (r : Board I × Board I) := (∀ i j, r.1 i j = r.2 j i) ∧ s.key r.1 = u
  have eq (p q : Board I) : (if s.key p = u ∧ s.key q = u then s.wt p q else 0) =
      if P (p,q) then sg ℤ p * sg ℤ q else 0 := by
    by_cases e : ∀ i j, p i j = q j i
    · have k : s.key q = s.key p := by simp [key,e]
      simp [P,e,k,wt,free]
    · have np : ¬P (p,q) := fun h => e h.1
      rw [ite_eq_right np]
      split
      · rename_i h
        have a := h.1.trans h.2.symm
        simp only [key,Prod.mk.injEq] at a
        obtain ⟨i,hi⟩ := not_forall.mp e
        obtain ⟨j,hj⟩ := not_forall.mp hi
        have ne : ¬(i = j ∧ (i = s.a ∨ i = s.b ∨ i = s.c)) := by
          rintro ⟨rfl,rfl|rfl|rfl⟩ <;> exact hj (by grind)
        have zero : s.free p q i j = 0 := by simp [free,ne,Matrix.one_apply,hj]
        rw [wt,prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) zero),mul_zero]
      · rfl
  have t := s.entry u u
  change s.T (x,x) (y,y) (z,z) = _ at t
  rw [t]
  simp only [eq]
  rw [← Fintype.sum_prod_type (fun r : Board I × Board I =>
    if P r then sg ℤ r.1 * sg ℤ r.2 else 0)]
  unfold three Latin.mass
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun L _ => (L.row,L.col)) ?_ ?_ ?_ ?_
  · intro L h
    exact mem_filter.mpr ⟨mem_univ _,L.agree,by
      simpa only [key,u,Prod.mk.injEq,and_assoc] using (mem_filter.mp h).2⟩
  · intro L _ M _ e
    exact Latin.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rintro ⟨p,q⟩ h
    have e := (mem_filter.mp h).2
    exact ⟨⟨p,q,e.1⟩,mem_filter.mpr ⟨mem_univ _,by
      simpa only [key,u,Prod.mk.injEq,and_assoc] using e.2⟩,rfl⟩
  · intros; rfl

end PrimeRota.Site
