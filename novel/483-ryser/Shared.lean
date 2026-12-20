import Rotation

namespace Ryser.Exchange
variable {n d : Nat} {L : Square n} {p t : Order n} {i j : Fin n} {xs : List (Fin n)}

/-- Every symbol outside xs has an occurrence fixed by both orders. -/
def Shared (L : Square n) (p t : Order n) (xs : List (Fin n)) :=
  ∀ s, s ∉ xs → ∃ r, p r = t r ∧ sym L p r = s

private theorem Shared.cap (h : Shared L p t xs) (size : xs.length ≤ 2) :
    (holes L p).length ≤ 2 := by
  apply Nat.le_trans _ size
  apply (hdnd L p).length_le_of_subset
  intro s hs
  apply Classical.byContradiction
  intro no
  obtain ⟨r,_,e⟩ := h s no
  exact mem_holes.mp hs (e ▸ present L p r)

private theorem Shared.keep (h : Shared L p t xs) (di : i ∈ diff p t)
    (dj : j ∈ diff p t) : Shared L (swap p i j) t xs := by
  intro s hs
  obtain ⟨r,e,g⟩ := h s hs
  have ri : r ≠ i := by rintro rfl; exact in_diff.mp di e
  have rj : r ≠ j := by rintro rfl; exact in_diff.mp dj e
  exact ⟨r,by simp [swap,ri,rj,e],by simpa [sym,swap,ri,rj] using g⟩

private theorem Shared.install (h : Shared L p t xs) (di : i ∈ diff p t)
    (dj : j ∈ diff p t) (src : p j = t i) :
    Shared L (swap p i j) t (xs.erase (sym L t i)) := by
  intro s hs
  by_cases e : s = sym L t i
  · exact ⟨i,by simp [swap,src],by simp [sym,swap,src,e]⟩
  exact h.keep di dj s (fun m => hs ((List.mem_erase_of_ne e).mpr m))

private theorem source (v : Valid p) (vt : Valid t) (di : i ∈ diff p t) :
    ∃ j, i ≠ j ∧ j ∈ diff p t ∧ p j = t i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp (v.symm.subset (List.mem_finRange (t i)))
  have ne : i ≠ j := by rintro rfl; exact in_diff.mp di e
  exact ⟨j,ne,in_diff.mpr (fun h => ne (inj vt (e.symm.trans h))),e⟩

private theorem finishShared (v : Valid p) (vt : Valid t)
    (h : Shared L p t xs) (size : xs.length ≤ 2)
    (dist : (diff p t).length ≤ d+1) : Route L t p d := by
  induction d generalizing p with
  | _ =>
    by_cases eq : p = t
    · subst p; exact .stop vt (h.cap size)
    obtain ⟨a,da⟩ : ∃ a, a ∈ diff p t := by
      apply Classical.byContradiction
      intro no
      exact eq (funext fun i => Classical.byContradiction fun ne => no ⟨i,in_diff.mpr ne⟩)
    obtain ⟨b,ne,db,e⟩ := source v vt da
    have lt := less da db e
    first
    | have nd : [a,b].Nodup := by simp [ne]
      have lb : 2 ≤ (diff p t).length := nd.length_le_of_subset (by simp [List.cons_subset,da,db])
      omega
    | rename_i d ih
      exact .step v (h.cap size) a b ne (ih (swap_valid v a b) (h.keep da db) (by omega))

/-- A common partial transversal of size n-3 suffices. The cost depends
    only on the number of disagreements, with no order or Latin law. -/
theorem shared_three (v : Valid p) (vt : Valid t) (cap : (holes L p).length ≤ 2)
    (endcap : (holes L t).length ≤ 2) (h : Shared L p t xs) (size : xs.length ≤ 3)
    (dist : (diff p t).length ≤ d+1) : Route L t p d := by
  by_cases fixed : ∀ s, s ∈ diag L t → ∃ i, p i = t i ∧ sym L p i = s
  · apply finishShared v vt (xs := holes L t) _ endcap dist
    intro s hs
    exact fixed s (Classical.byContradiction fun m => hs (mem_holes.mpr m))
  apply Classical.byContradiction
  intro no
  apply fixed
  intro s hs
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,_,e⟩ := List.mem_map.mp hs
  change sym L t i = s at e
  have mem : sym L t i ∈ xs := by
    rw [e]; exact Classical.byContradiction fun m => bad (h s m)
  have di := in_diff.mpr (show p i ≠ t i from fun a => bad ⟨i,a,by simpa [sym,a] using e⟩)
  obtain ⟨j,ne,dj,src⟩ := source v vt di
  have lt := less di dj src
  cases d with
  | zero =>
    have nd : [i,j].Nodup := by simp [ne]
    have lb : 2 ≤ (diff p t).length := nd.length_le_of_subset (by simp [List.cons_subset,di,dj])
    omega
  | succ d =>
    have len := (List.perm_cons_erase mem).length_eq
    rw [List.length_cons] at len
    exact no (.step v cap i j ne (finishShared (swap_valid v i j) vt
      (h.install di dj src) (by omega) (by omega)))

end Ryser.Exchange

namespace Ryser.Exchange
variable {n d : Nat} {L : Square n} {p t : Order n} {xs : List (Fin n)} {s : Fin n}

/-- A fourth exposed symbol is allowed when the target recovers the
    starting hole. The target can itself have two holes. -/
theorem shared_four (v : Valid p) (vt : Valid t) (one : holes L p = [s])
    (endcap : (holes L t).length ≤ 2) (hit : s ∈ diag L t)
    (h : Shared L p t xs) (size : xs.length ≤ 4)
    (dist : (diff p t).length ≤ d+1) : Route L t p d := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp hit
  change sym L t i = s at e
  have absent : s ∉ diag L p := mem_holes.mp (by simp [one])
  have mem : sym L t i ∈ xs := by
    rw [e]
    apply Classical.byContradiction
    intro no
    obtain ⟨r,_,eq⟩ := h s no
    exact absent (eq ▸ present L p r)
  have di : i ∈ diff p t := by
    apply in_diff.mpr
    intro eq
    exact absent (by simpa [sym,eq,show L i (t i) = s from e] using present L p i)
  obtain ⟨j,ne,dj,src⟩ := source v vt di
  have f : Fix L p t s i j := ⟨by simp [one],src,e,ne,di,dj⟩
  have lt := less di dj src
  cases d with
  | zero =>
    have nd : [i,j].Nodup := by simp [ne]
    have lb : 2 ≤ (diff p t).length := nd.length_le_of_subset (by simp [List.cons_subset,di,dj])
    omega
  | succ d =>
    have len := (List.perm_cons_erase mem).length_eq
    rw [List.length_cons] at len
    exact .step v (by simp [one]) i j ne (shared_three (swap_valid v i j) vt
      (f.first one) endcap (h.install di dj src) (by omega) (by omega))

/-- Successive one-cell changes of a partial transversal leave n-3
    cells fixed at each step. Different steps may use different cores. -/
inductive Slide (L : Square n) : Order n → Prop
  | done {q : Order n} (tr : Transversal L (cols q)) : Slide L q
  | change {p q : Order n} (v : Valid p) (cap : (holes L p).length ≤ 2)
      (xs : List (Fin n)) (size : xs.length ≤ 3) (h : Shared L p q xs)
      (next : Slide L q) : Slide L p

theorem Slide.lift (path : Slide L p) : ∃ d, Repair L p d := by
  induction path with
  | done tr => exact ⟨0,.done tr⟩
  | @change r q v cap xs size h next ih =>
    obtain ⟨d,tail⟩ := ih
    have safe : Valid q ∧ (holes L q).length ≤ 2 := by
      cases next with
      | done tr => exact ⟨(diag_perm.mp tr).1,by rw [clear tr]; decide⟩
      | change w ok => exact ⟨w,ok⟩
    exact ⟨_,(shared_three v safe.1 cap safe.2 h size
      (d := (diff r q).length - 1) (by omega)).append tail⟩
end Ryser.Exchange
