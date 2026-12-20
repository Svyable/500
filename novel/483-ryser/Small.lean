import Exchange
namespace Ryser.Exchange
variable {n : Nat}

private def Colours (f : Order n) :=
  ∃ c : Fin n → Bool, ∀ i, i ≠ f i → c (f i) = !c i

private def fixed (f : Order n) := (List.finRange n).filter fun i => f i == i

private def mask (m : Fin 32) (i : Fin n) := m.val.testBit i.val

private def tab (a b c d e : Fin 5) (i : Fin 5) : Fin 5 :=
  (#v[a,b,c,d,e] : Vector (Fin 5) 5).get i

set_option maxHeartbeats 6000000 in
private theorem check5 :
    ∀ a b c d e : Fin 5, [a,b,c,d,e].Perm [0,1,2,3,4] →
      let f := tab a b c d e
      (fixed f).length = 1 → ∃ m : Fin 32, ∀ i, i ≠ f i → mask m (f i) = !mask m i := by
  decide +kernel

private def tab3 (a b c : Fin 3) (i : Fin 3) : Fin 3 :=
  (#v[a,b,c] : Vector (Fin 3) 3).get i

private theorem check3 :
    ∀ a b c : Fin 3, [a,b,c].Perm [0,1,2] →
      let f := tab3 a b c
      (fixed f).length = 1 → ∃ m : Fin 32, ∀ i, i ≠ f i → mask m (f i) = !mask m i := by
  decide +kernel

private theorem colour_small (odd : n % 2 = 1) (lt : n < 7) (f : Order n)
    (v : Valid f) (one : (fixed f).length = 1) : Colours f := by
  have hn : n = 1 ∨ n = 3 ∨ n = 5 := by omega
  rcases hn with rfl | rfl | rfl
  · exact ⟨fun _ => false, fun i ne => False.elim (ne (by omega))⟩
  · have eq : tab3 (f 0) (f 1) (f 2) = f := by
      funext i
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    have h := check3 (f 0) (f 1) (f 2) v
    dsimp only at h
    rw [eq] at h
    obtain ⟨m,hm⟩ := h one
    exact ⟨mask m, hm⟩
  · have eq : tab (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
      funext i
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
    have h := check5 (f 0) (f 1) (f 2) (f 3) (f 4) v
    dsimp only at h
    rw [eq] at h
    obtain ⟨m,hm⟩ := h one
    exact ⟨mask m, hm⟩

theorem small_converse {L : Square n} (lat : Latin L) (odd : n % 2 = 1)
    (lt : n < 7) {p : Order n} (t : Transversal L (cols p)) :
    BipartiteSymbols (fun i j => L i (p j)) := by
  obtain ⟨v,hd⟩ := diag_perm.mp t
  have h := reordered lat v
  intro s
  have row (i : Fin n) : ∃ j, L i (p j) = s := by
    obtain ⟨j, _, hj⟩ := List.mem_map.mp ((h.1 i).symm.subset (List.mem_finRange s))
    exact ⟨j, hj⟩
  let f := fun i => (row i).choose
  have hf (i) : L i (p (f i)) = s := (row i).choose_spec
  have unique (i j) (e : L i (p j) = s) : j = f i :=
    inj (h.1 i) (e.trans (hf i).symm)
  have vf : Valid f := by
    apply List.Perm.symm
    apply Ryser.full (List.nodup_finRange n) _ (by simp [cols])
    intro j _
    obtain ⟨i, hi, hij⟩ := List.mem_map.mp ((h.2 j).symm.subset (List.mem_finRange s))
    exact List.mem_map.mpr ⟨i, hi, (unique i j hij).symm⟩
  have one : (fixed f).length = 1 := by
    obtain ⟨i, hi, e⟩ := List.mem_map.mp (hd.symm.subset (List.mem_finRange s))
    have eq : (fixed f).Perm [i] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (by simp)).mpr
      intro j
      simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, List.mem_singleton]
      constructor
      · intro hj
        have he := hf j
        rw [hj] at he
        exact inj (f := fun k => L k (p k)) hd (he.trans e.symm)
      · rintro rfl
        exact (unique j j e).symm
    exact eq.length_eq
  obtain ⟨c,hc⟩ := colour_small odd lt f vf one
  refine ⟨c, fun i j e ne => ?_⟩
  rw [unique i j e] at ne ⊢
  exact hc i ne

end Ryser.Exchange
