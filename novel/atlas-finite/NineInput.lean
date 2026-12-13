import Trifference

namespace Atlas.Tri

/-- The only external exclusion needed: no 27-row, length-nine code
    has a one-column shortening with at least 19 rows. -/
def Exclusion9 := ∀ {A R I}, Code A R I → I.length = 9 → R.length = 27 →
  ∀ i ∈ I, ∀ a, (dropAt A R i a).length ≤ 18

theorem from_exclusion (E : Exclusion9) : Nine := by
  have balanced {A R I} (C : Code A R I) (len : I.length = 9) (sz : R.length = 27)
      (i : Nat) (hi : i ∈ I) (a : Fin 3) : col A R i a = 9 := by
    have lo (b : Fin 3) : 9 ≤ col A R i b := by
      have := E C len sz i hi b
      have := size_drop A R i b
      omega
    have := col_sum A R i
    have := lo 0
    have := lo 1
    have := lo 2
    have e : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases e with rfl|rfl|rfl <;> omega
  refine ⟨?_, balanced⟩
  intro A R I C len
  by_cases small : R.length ≤ 27
  · exact small
  have sub {S : List Nat} (s : S.Sublist R) : Code A S I := by
    refine ⟨C.rows.sublist s,C.cols,?_⟩
    intro x hx y hy z hz
    exact C.sep x (s.subset hx) y (s.subset hy) z (s.subset hz)
  have h28 : (R.take 28).length = 28 := by rw [List.length_take]; omega
  have main (l : List Nat) (s : l.Sublist R) (hl : l.length = 28) : False := by
    match l with
    | [] | [_] | [_,_] => simp at hl
    | x::y::z::tail =>
      have nd := (sub s).rows
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      obtain ⟨i,hi,sep⟩ := (sub s).sep x (by simp) y (by simp) z (by simp)
        nd.1.1 nd.1.2.1 nd.2.1.1
      have sx : (x::z::tail).Sublist R :=
        (List.Sublist.cons_cons x (List.Sublist.cons y (List.Sublist.refl _))).trans s
      have sy : (y::z::tail).Sublist R :=
        (List.Sublist.cons x (List.Sublist.refl _)).trans s
      simp only [List.length_cons] at hl
      have u := balanced (sub sx) len (by simp only [List.length_cons]; omega) i hi (A x i)
      have v := balanced (sub sy) len (by simp only [List.length_cons]; omega) i hi (A x i)
      have ne := Ne.symm sep.1
      simp [col, List.countP_cons, ne] at u v
      omega
  exact False.elim (main _ (List.take_sublist 28 R) h28)

theorem eleven_of_exclusion (E : Exclusion9) : Upper 11 59 := upper11 (from_exclusion E)
theorem twelve_of_exclusion (E : Exclusion9) : Upper 12 88 := upper12 (from_exclusion E)

#print axioms from_exclusion
#print axioms eleven_of_exclusion
#print axioms twelve_of_exclusion
end Atlas.Tri
