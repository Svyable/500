import Latin

namespace PrimeRota.Trade
open Equiv Finset
open scoped Classical

variable {V : Type} [Fintype V]

/-- Delete two outgoing arrows from a permutation. A union of components
avoiding u contains precisely two of v, f u and f v. -/
lemma pathCut (f : Perm V) (u v : V) (uv : u ≠ v) :
    ∃ t : V → Prop, ¬ t u ∧
      ((t v ∧ t (f u) ∧ ¬ t (f v)) ∨ (t v ∧ ¬ t (f u) ∧ t (f v)) ∨
        (¬ t v ∧ t (f u) ∧ t (f v))) ∧
      ∀ w, w ≠ u → w ≠ v → (t w ↔ t (f w)) := by
  let R := fun w : V => ∀ P : V → Prop, P (f u) →
    (∀ x, x ≠ u → x ≠ v → P x → P (f x)) → P w
  have init : R (f u) := fun _ h _ => h
  have step (w : V) (hu : w ≠ u) (hv : w ≠ v) (hw : R w) : R (f w) :=
    fun P h k => k w hu hv (hw P h k)
  have casesR (w : V) (hw : R (f w)) : w = u ∨ (w ≠ u ∧ w ≠ v ∧ R w) := by
    let P := fun z => z = f u ∨ ∃ x, x ≠ u ∧ x ≠ v ∧ R x ∧ z = f x
    have sub (z) (hz : P z) : R z := by
      rcases hz with rfl|⟨x,xu,xv,hx,rfl⟩
      · exact init
      exact step x xu xv hx
    rcases hw P (.inl rfl) (fun x xu xv hx => .inr ⟨x,xu,xv,sub x hx,rfl⟩) with
      e|⟨x,xu,xv,hx,e⟩
    · exact .inl (f.injective e)
    rw [f.injective e]
    exact .inr ⟨xu,xv,hx⟩
  have miss : ¬ R (f v) := fun h => (casesR v h).elim (Ne.symm uv) (fun e => e.2.1 rfl)
  have stable (w : V) (hu : w ≠ u) (hv : w ≠ v) : R w ↔ R (f w) :=
    ⟨step w hu hv,fun h => ((casesR w h).resolve_left hu).2.2⟩
  let g := fun w => if R w then (1:ℤ) else 0
  have diff (w : V) : g (f w) - g w =
      (if w = u then 1 - g u else 0) - (if w = v then g v else 0) := by
    by_cases hu : w = u
    · subst w; simp [g,init,uv]
    by_cases hv : w = v
    · subst w; simp [g,miss,uv.symm]
    simp [g,hu,hv,stable w hu hv]
  have h : (∑ w, (g (f w) - g w)) = ∑ w, ((if w = u then 1 - g u else 0) - (if w = v then g v else 0)) := sum_congr rfl (fun w _ => diff w)
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp f g] at h
  simp only [sub_self,sum_ite_eq',mem_univ,ite_true] at h
  by_cases ru : R u
  · have rv : ¬ R v := by intro e; simp [g,ru,e] at h
    exact ⟨fun w => ¬ R w,not_not.mpr ru,.inr (.inl ⟨rv,not_not.mpr init,miss⟩),
      fun w hu hv => not_congr (stable w hu hv)⟩
  have rv : R v := by by_contra e; simp [g,ru,e] at h
  exact ⟨R,ru,.inl ⟨rv,init,miss⟩,stable⟩

end PrimeRota.Trade
