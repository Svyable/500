import Shared
namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p q : Order n} {i j : Fin n}

theorem Shared.flip {xs : List (Fin n)} (h : Shared L p q xs) : Shared L q p xs := by
  intro s hs
  obtain ⟨r,e,g⟩ := h s hs
  exact ⟨r,e.symm,by simpa [sym,e] using g⟩

/-- A legal swap without a shared core must lose both original symbols. -/
private theorem exposed (cap : (holes L p).length ≤ 2)
    (outside : ∀ r, r ≠ i → r ≠ j → p r = q r)
    (lost : sym L p i ≠ sym L q i) (cross : sym L p i ≠ sym L q j)
    (no : ∀ xs, xs.length ≤ 3 → ¬ Shared L p q xs) :
    sym L p i ≠ sym L p j ∧ sym L p i ∈ holes L q := by
  have force (keep : sym L p i = sym L p j ∨
      ∃ r, p r = q r ∧ sym L p r = sym L p i) : False := by
    apply no (sym L p j :: holes L p) (by simp; omega)
    intro s hs
    simp only [List.mem_cons,not_or] at hs
    have old : s ∈ diag L p := Classical.byContradiction fun m => hs.2 (mem_holes.mpr m)
    obtain ⟨r,_,e⟩ := List.mem_map.mp old
    change sym L p r = s at e
    have rj : r ≠ j := by rintro rfl; exact hs.1 e.symm
    by_cases ri : r = i
    · rw [ri] at e
      rw [← e]
      exact keep.resolve_left (fun h => hs.1 (e.symm.trans h))
    exact ⟨r,outside r ri rj,e⟩
  refine ⟨fun e => force (.inl e),mem_holes.mpr ?_⟩
  intro old
  obtain ⟨r,_,e⟩ := List.mem_map.mp old
  change sym L q r = sym L p i at e
  have ri : r ≠ i := by rintro rfl; exact lost e.symm
  have rj : r ≠ j := by rintro rfl; exact cross e.symm
  have eq := outside r ri rj
  exact force (.inr ⟨r,eq,by simpa [sym,eq] using e⟩)

private theorem pair {a b : Fin n} (cap : (holes L p).length ≤ 2) (ne : a ≠ b)
    (ma : a ∈ holes L p) (mb : b ∈ holes L p) : (holes L p).Perm [a,b] := by
  have sub : [a,b] ⊆ holes L p := by simp [List.cons_subset,ma,mb]
  have nd : [a,b].Nodup := by simp [ne]
  have lb : 2 ≤ (holes L p).length := nd.length_le_of_subset sub
  exact (Ryser.full nd sub (by simp; omega)).symm

theorem switch_only (lat : Latin L) (v : Valid p) (ne : i ≠ j)
    (cap : (holes L p).length ≤ 2) (endcap : (holes L (swap p i j)).length ≤ 2)
    (no : ∀ xs, xs.length ≤ 3 → ¬ Shared L p (swap p i j) xs) :
    (holes L p).Perm [L i (p j),L j (p i)] ∧
    (holes L (swap p i j)).Perm [sym L p i,sym L p j] := by
  let q := swap p i j
  have out (r) (ri : r ≠ i) (rj : r ≠ j) : p r = q r := by simp [q,swap,ri,rj]
  have qi : sym L q i = L i (p j) := by simp [q,sym,swap]
  have qj : sym L q j = L j (p i) := by simp [q,sym,swap,ne.symm]
  have ii : sym L p i ≠ sym L q i := by rw [qi]; exact fun e => ne (inj v (inj (lat.1 i) e))
  have jj : sym L p j ≠ sym L q j := by rw [qj]; exact fun e => ne.symm (inj v (inj (lat.1 j) e))
  have ij : sym L p i ≠ sym L q j := by rw [qj]; exact fun e => ne (inj (lat.2 _) e)
  have ji : sym L p j ≠ sym L q i := by rw [qi]; exact fun e => ne.symm (inj (lat.2 _) e)
  have rev : ∀ xs, xs.length ≤ 3 → ¬ Shared L q p xs := fun xs h g => no xs h g.flip
  have a := exposed cap out ii ij no
  have b := exposed cap (fun r rj ri => out r ri rj) jj ji no
  have c := exposed endcap (fun r ri rj => (out r ri rj).symm) ii.symm ji.symm rev
  have d := exposed endcap (fun r rj ri => (out r ri rj).symm) jj.symm ij.symm rev
  exact ⟨by rw [← qi,← qj]; exact pair cap c.1 c.2 d.2,pair endcap a.1 a.2 b.2⟩

end Ryser.Exchange

namespace Ryser.Exchange
/-- The first entry into the slide-solvable set on a successful repair
    must exchange both holes simultaneously. -/
theorem first_switch {n d : Nat} {L : Square n} {p : Order n} (lat : Latin L)
    (repair : Repair L p d) (no : ¬ Slide L p) :
    ∃ w i j, Reach L p w ∧ Valid w ∧ i ≠ j ∧ ¬ Slide L w ∧ Slide L (swap w i j) ∧
      (holes L w).Perm [L i (w j),L j (w i)] ∧
      (holes L (swap w i j)).Perm [sym L w i,sym L w j] := by
  suffices ∀ m q, Repair L q m → Reach L p q → ¬ Slide L q →
      ∃ w i j, Reach L p w ∧ Valid w ∧ i ≠ j ∧ ¬ Slide L w ∧ Slide L (swap w i j) ∧
        (holes L w).Perm [L i (w j),L j (w i)] ∧
        (holes L (swap w i j)).Perm [sym L w i,sym L w j] from
    this d p repair .start no
  intro m q path
  induction path with
  | done tr => exact fun _ bad => False.elim (bad (.done tr))
  | @step w _ v cap i j ne tail ih =>
    intro reached bad
    have ok : (holes L (swap w i j)).length ≤ 2 := by
      cases tail with
      | done tr => rw [clear tr]; decide
      | step _ c _ _ _ _ => exact c
    by_cases good : Slide L (swap w i j)
    · exact ⟨w,i,j,reached,v,ne,bad,good,switch_only lat v ne cap ok
        (fun xs size h => bad (.change v cap xs size h good))⟩
    exact ih (.step reached i j ne ok) good
end Ryser.Exchange
