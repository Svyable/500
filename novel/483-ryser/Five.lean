import Borrow
namespace Ryser.Exchange
private def row5 (a b c d e i : Fin 5) := (#v[a,b,c,d,e] : Vector (Fin 5) 5).get i

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 10000000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
-- Entries are checked as soon as both partial lines are known.
private theorem reduced :
    ∀ a : Fin 5, [1,a].Nodup → [1,a].Nodup →
    ∀ b : Fin 5, [1,a,b].Nodup → [2,b].Nodup →
    ∀ c : Fin 5, [1,a,b,c].Nodup → [3,c].Nodup →
    ∀ d : Fin 5, [1,a,b,c,d].Nodup → [4,d].Nodup →
    ∀ e : Fin 5, [2,e].Nodup → [1,a,e].Nodup →
    ∀ f : Fin 5, [2,e,f].Nodup → [2,b,f].Nodup →
    ∀ g : Fin 5, [2,e,f,g].Nodup → [3,c,g].Nodup →
    ∀ h : Fin 5, [2,e,f,g,h].Nodup → [4,d,h].Nodup →
    ∀ i : Fin 5, [3,i].Nodup → [1,a,e,i].Nodup →
    ∀ j : Fin 5, [3,i,j].Nodup → [2,b,f,j].Nodup →
    ∀ k : Fin 5, [3,i,j,k].Nodup → [3,c,g,k].Nodup →
    ∀ l : Fin 5, [3,i,j,k,l].Nodup → [4,d,h,l].Nodup →
    ∀ m : Fin 5, [4,m].Nodup → [1,a,e,i,m].Nodup →
    ∀ n : Fin 5, [4,m,n].Nodup → [2,b,f,j,n].Nodup →
    ∀ o : Fin 5, [4,m,n,o].Nodup → [3,c,g,k,o].Nodup →
    ∀ p : Fin 5, [4,m,n,o,p].Nodup → [4,d,h,l,p].Nodup →
    [0,a,f,k,p].Perm [0,1,2,3,4] ∨
    [0,a,g,l,n].Perm [0,1,2,3,4] ∨
    [0,a,h,j,o].Perm [0,1,2,3,4] ∨
    [0,b,g,i,p].Perm [0,1,2,3,4] ∨
    [0,b,h,k,m].Perm [0,1,2,3,4] ∨
    [0,c,e,j,p].Perm [0,1,2,3,4] ∨
    [0,c,f,l,m].Perm [0,1,2,3,4] ∨
    [0,d,e,k,n].Perm [0,1,2,3,4] ∨
    [0,d,f,i,o].Perm [0,1,2,3,4] ∨
    [0,b,e,l,o].Perm [0,1,2,3,4] ∨
    [1,b,2,k,p].Perm [0,1,2,3,4] ∨
    [1,b,g,3,p].Perm [0,1,2,3,4] ∨
    [1,b,h,k,4].Perm [0,1,2,3,4] ∨
    [1,c,f,3,p].Perm [0,1,2,3,4] ∨
    [1,d,f,k,4].Perm [0,1,2,3,4] ∨
    [2,1,g,i,p].Perm [0,1,2,3,4] ∨
    [2,1,h,k,m].Perm [0,1,2,3,4] ∨
    [3,a,2,l,n].Perm [0,1,2,3,4] ∨
    [3,a,h,j,4].Perm [0,1,2,3,4] ∨
    [4,a,2,j,o].Perm [0,1,2,3,4] ∨
    [4,a,g,3,n].Perm [0,1,2,3,4] ∨
    [2,a,g,3,p].Perm [0,1,2,3,4] ∨
    [2,a,h,k,4].Perm [0,1,2,3,4] := by
  decide +kernel

private theorem norm5 (A : Square 5) (lat : Latin A)
    (r : ∀ j, A 0 j = j) (c : ∀ i, A i 0 = i) :
    ∃ t, Transversal A (cols t) := by
  have rows (i : Fin 5) : [i,A i 1,A i 2,A i 3,A i 4].Nodup := by
    have h : [A i 0,A i 1,A i 2,A i 3,A i 4].Nodup :=
      (lat.1 i).symm.nodup (List.nodup_finRange 5)
    rwa [c] at h
  have cs (j : Fin 5) : [j,A 1 j,A 2 j,A 3 j,A 4 j].Nodup := by
    have h : [A 0 j,A 1 j,A 2 j,A 3 j,A 4 j].Nodup :=
      (lat.2 j).symm.nodup (List.nodup_finRange 5)
    rwa [r] at h
  have h := reduced
    (A 1 1) ((rows 1).take (i := 2)) ((cs 1).take (i := 2))
    (A 1 2) ((rows 1).take (i := 3)) ((cs 2).take (i := 2))
    (A 1 3) ((rows 1).take (i := 4)) ((cs 3).take (i := 2))
    (A 1 4) ((rows 1).take (i := 5)) ((cs 4).take (i := 2))
    (A 2 1) ((rows 2).take (i := 2)) ((cs 1).take (i := 3))
    (A 2 2) ((rows 2).take (i := 3)) ((cs 2).take (i := 3))
    (A 2 3) ((rows 2).take (i := 4)) ((cs 3).take (i := 3))
    (A 2 4) ((rows 2).take (i := 5)) ((cs 4).take (i := 3))
    (A 3 1) ((rows 3).take (i := 2)) ((cs 1).take (i := 4))
    (A 3 2) ((rows 3).take (i := 3)) ((cs 2).take (i := 4))
    (A 3 3) ((rows 3).take (i := 4)) ((cs 3).take (i := 4))
    (A 3 4) ((rows 3).take (i := 5)) ((cs 4).take (i := 4))
    (A 4 1) ((rows 4).take (i := 2)) ((cs 1).take (i := 5))
    (A 4 2) ((rows 4).take (i := 3)) ((cs 2).take (i := 5))
    (A 4 3) ((rows 4).take (i := 4)) ((cs 3).take (i := 5))
    (A 4 4) ((rows 4).take (i := 5)) ((cs 4).take (i := 5))
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨row5 0 1 2 3 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 1,A 2 2,A 3 3,A 4 4].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 1 3 4 2, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 1,A 2 3,A 3 4,A 4 2].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 1 4 2 3, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 1,A 2 4,A 3 2,A 4 3].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 2 3 1 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 2,A 2 3,A 3 1,A 4 4].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 2 4 3 1, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 2,A 2 4,A 3 3,A 4 1].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 3 1 2 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 3,A 2 1,A 3 2,A 4 4].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 3 2 4 1, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 3,A 2 2,A 3 4,A 4 1].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 4 1 3 2, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 4,A 2 1,A 3 3,A 4 2].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 4 2 1 3, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 4,A 2 2,A 3 1,A 4 3].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 0 2 1 4 3, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 0,A 1 2,A 2 1,A 3 4,A 4 3].Perm [0,1,2,3,4]
    simp only [r]
    exact h
  · refine ⟨row5 1 2 0 3 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 1,A 1 2,A 2 0,A 3 3,A 4 4].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 1 2 3 0 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 1,A 1 2,A 2 3,A 3 0,A 4 4].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 1 2 4 3 0, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 1,A 1 2,A 2 4,A 3 3,A 4 0].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 1 3 2 0 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 1,A 1 3,A 2 2,A 3 0,A 4 4].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 1 4 2 3 0, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 1,A 1 4,A 2 2,A 3 3,A 4 0].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 2 0 3 1 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 2,A 1 0,A 2 3,A 3 1,A 4 4].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 2 0 4 3 1, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 2,A 1 0,A 2 4,A 3 3,A 4 1].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 3 1 0 4 2, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 3,A 1 1,A 2 0,A 3 4,A 4 2].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 3 1 4 2 0, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 3,A 1 1,A 2 4,A 3 2,A 4 0].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 4 1 0 2 3, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 4,A 1 1,A 2 0,A 3 2,A 4 3].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 4 1 3 0 2, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 4,A 1 1,A 2 3,A 3 0,A 4 2].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 2 1 3 0 4, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 2,A 1 1,A 2 3,A 3 0,A 4 4].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
  · refine ⟨row5 2 1 4 3 0, diag_perm.mpr ⟨by unfold Valid; decide, ?_⟩⟩
    change [A 0 2,A 1 1,A 2 4,A 3 3,A 4 0].Perm [0,1,2,3,4]
    simp only [r,c]
    exact h
variable {n : Nat}

private theorem inverse {f : Order n} (v : Valid f) :
    ∃ g : Order n, Valid g ∧ (∀ i, f (g i) = i) ∧ (∀ i, g (f i) = i) := by
  have ex (i : Fin n) : ∃ j, f j = i := by
    obtain ⟨j,_,e⟩ := List.mem_map.mp (v.symm.subset (List.mem_finRange i))
    exact ⟨j,e⟩
  let g := fun i => (ex i).choose
  have a (i) : f (g i) = i := (ex i).choose_spec
  have b (i) : g (f i) = i := inj v (a (f i))
  refine ⟨g,?_,a,b⟩
  apply List.Perm.symm
  apply Ryser.full (List.nodup_finRange n) _ (by simp [cols])
  exact fun i _ => List.mem_map.mpr ⟨f i,List.mem_finRange _,b i⟩

private theorem compose {f g : Order n} (vf : Valid f) (vg : Valid g) :
    Valid (fun i => f (g i)) := by
  unfold Valid cols at *
  simpa only [List.map_map,Function.comp_def] using (vg.map f).trans vf

theorem latin_five (L : Square 5) (lat : Latin L) : ∃ t, Transversal L (cols t) := by
  obtain ⟨c,vc,hc,_⟩ := inverse (f := L 0) (lat.1 0)
  obtain ⟨r,vr,hr,_⟩ := inverse (f := fun i => L i (c 0)) (lat.2 (c 0))
  have rz : r 0 = 0 := inj (lat.2 (c 0)) ((hr 0).trans (hc 0).symm)
  let A : Square 5 := fun i j => L (r i) (c j)
  have ha : Latin A := ⟨fun i => compose (f := L (r i)) (lat.1 _) vc,
    fun j => compose (f := fun k => L k (c j)) (lat.2 _) vr⟩
  obtain ⟨t,h⟩ := norm5 A ha (by simpa [A,rz] using hc) hr
  obtain ⟨u,vu,hu,_⟩ := inverse vr
  obtain ⟨vt,ht⟩ := diag_perm.mp h
  refine ⟨fun i => c (t (u i)), diag_perm.mpr ⟨compose vc (compose vt vu),?_⟩⟩
  have vv := compose (f := sym A t) ht vu
  simpa only [Valid,cols,sym,A,hu,diag] using vv

theorem through_five {L : Square n} (lat : Latin L) (odd : n % 2 = 1) (small : n ≤ 5)
    {p : Order n} (v : Valid p) (one : (holes L p).length = 1) : Repair L p 4 := by
  obtain ⟨t,ht⟩ : ∃ t, Transversal L (cols t) := by
    by_cases h : n = 5
    · subst n
      exact latin_five L lat
    obtain ⟨t,_,ht⟩ := smaller odd (by omega) lat v
    exact ⟨t,ht⟩
  apply radius_five v ht (by omega) _ (by decide)
  exact Nat.le_trans (List.length_filter_le _ _) (by simpa using small)

end Ryser.Exchange
