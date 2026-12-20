import Exchange

namespace Ryser.Exchange
variable {n : Nat}

theorem swap_valid {p : Order n} (v : Valid p) (i j : Fin n) :
    Valid (swap p i j) := by
  apply List.Perm.symm
  apply Ryser.full (List.nodup_finRange n) _ (by simp [cols])
  intro s hs
  obtain ⟨k, _, hk⟩ := List.mem_map.mp (v.symm.subset hs)
  by_cases ki : k = i
  · subst k
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, by
      by_cases ji : j = i <;> simp [swap, ji, hk]⟩
  by_cases kj : k = j
  · subst k
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [swap, hk]⟩
  exact List.mem_map.mpr ⟨k, List.mem_finRange k, by simp [swap, ki, kj, hk]⟩

private theorem all_hit {L : Square n} {p : Order n} (v : Valid p)
    (zero : (holes L p).length = 0) : Transversal L (cols p) := by
  refine diag_perm.mpr ⟨v, .symm (Ryser.full (List.nodup_finRange n) ?_ (by simp [diag]))⟩
  intro s _
  apply Classical.byContradiction
  intro miss
  have hm := mem_holes.mpr miss
  rw [List.length_eq_zero_iff.mp zero] at hm
  contradiction

/-- Every one-hole state has a neutral move that fills the missing
    symbol and displaces a different one. No tie-breaking can finish. -/
theorem neutral {L : Square n} (lat : Latin L) {p : Order n} (v : Valid p)
    (one : (holes L p).length = 1) :
    ∃ i j, i ≠ j ∧ Valid (swap p i j) ∧ (holes L (swap p i j)).length = 1 ∧
      holes L (swap p i j) ≠ holes L p := by
  obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp one
  have miss : s ∉ diag L p := mem_holes.mp (by simp [hs])
  obtain ⟨i,k,ik,rep⟩ : ∃ i k, i ≠ k ∧ L i (p i) = L k (p k) := by
    apply Classical.byContradiction
    intro h
    have nd : (diag L p).Nodup := by
      apply List.Pairwise.map _ _ (List.nodup_finRange n)
      exact fun i k ne e => h ⟨i,k,ne,e⟩
    have perm := Ryser.full nd (ys := List.finRange n)
      (fun _ _ => List.mem_finRange _) (by simp [diag])
    exact miss (perm.symm.subset (List.mem_finRange s))
  obtain ⟨j,_,e⟩ := List.mem_map.mp (((reordered lat v).1 i).symm.subset (List.mem_finRange s))
  have ne : i ≠ j := by
    rintro rfl
    exact miss (List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩)
  let q := swap p i j
  have vq := swap_valid v i j
  have got : s ∈ diag L q :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,by simpa [q, swap] using e⟩
  have sub : holes L q ⊆ [L j (p j)] := by
    intro a ha
    have absent := mem_holes.mp ha
    have old : a ∈ diag L p := by
      apply Classical.byContradiction
      intro h
      have m := mem_holes.mpr h
      rw [hs, List.mem_singleton] at m
      exact absent (m.symm ▸ got)
    obtain ⟨r,_,hr⟩ := List.mem_map.mp old
    rw [List.mem_singleton, ← hr]
    by_cases rj : r = j
    · rw [rj]
    by_cases ri : r = i
    · subst r
      by_cases kj : k = j
      · rw [rep, kj]
      exact False.elim (absent (List.mem_map.mpr ⟨k, List.mem_finRange k, by
        simpa [q, swap, Ne.symm ik, kj, ← rep] using hr⟩))
    exact False.elim (absent (List.mem_map.mpr ⟨r, List.mem_finRange r, by
      simpa [q, swap, ri, rj] using hr⟩))
  have nd : (holes L q).Nodup := (List.nodup_finRange n).filter _
  have upper : (holes L q).length ≤ 1 := nd.length_le_of_subset sub
  have lower : (holes L q).length ≠ 0 :=
    fun z => (trapped lat one (.step .start v i j ne (Nat.le_trans upper (by omega)))).2
      (all_hit vq z)
  refine ⟨i,j,ne,vq,show (holes L q).length = 1 by omega,?_⟩
  intro eq
  exact mem_holes.mp (show s ∈ holes L q by rw [show holes L q = _ from eq, hs]; simp) got

theorem mobile_trap {L : Square n} (lat : Latin L) {p q : Order n} (v : Valid p)
    (one : (holes L p).length = 1) (w : Walk L p q) :
    ¬ Transversal L (cols q) ∧
    ∃ r, Walk L p r ∧ (holes L r).length = 1 ∧ holes L r ≠ holes L q := by
  have vq : Valid q := by
    cases w with
    | start => exact v
    | step _ u i j _ _ => exact swap_valid u i j
  obtain ⟨bound, bad⟩ := trapped lat one w
  have pos : (holes L q).length ≠ 0 := fun z => bad (all_hit vq z)
  obtain ⟨i,j,ne,_,size,diff⟩ := neutral lat vq (by omega)
  exact ⟨bad, _, .step w vq i j ne (by omega), size, diff⟩

end Ryser.Exchange
