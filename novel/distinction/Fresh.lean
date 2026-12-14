import Init
set_option autoImplicit false
namespace Distinction.Fresh

-- Exact reproduction of the survival probabilities 2^-t using one
-- pre-sampled uniform random seed with M equiprobable values.
def uniformHit (N M : Nat) :=
  0 < M ∧ ∃ count : Nat → Nat, ∀ t, t ≤ N → count t * 2^t = M

theorem uniform_iff (N M : Nat) :
    uniformHit N M ↔ 0 < M ∧ 2^N ∣ M := by
  constructor
  · rintro ⟨pos,c,h⟩
    exact ⟨pos,c N,by rw [Nat.mul_comm,h N (by omega)]⟩
  · rintro ⟨pos,w,e⟩
    refine ⟨pos,fun t => w * 2^(N-t),?_⟩
    intro t ht
    rw [Nat.mul_assoc,← Nat.pow_add, Nat.sub_add_cancel ht,Nat.mul_comm]
    exact e.symm

theorem uniform_min (N : Nat) : uniformHit N (2^N) ∧
    ∀ M, uniformHit N M → 2^N ≤ M := by
  rw [uniform_iff]
  refine ⟨⟨Nat.pow_pos (by decide),Nat.dvd_refl _⟩,?_⟩
  intro M h
  exact Nat.le_of_dvd h.1 ((uniform_iff _ _).mp h).2

-- Different survival thresholds yield nested sets of seed ranks.
theorem nested (N i j : Nat) (h : i ≤ j) (r : Nat) (live : r < 2^(N-j)) :
    r < 2^(N-i) := Nat.lt_of_lt_of_le live (Nat.pow_le_pow_right (by decide) (by omega))

-- Each first-rise time (including the no-rise outcome) is observable.
-- Nonuniform seed weights can differ but one seed realizes only one history.
theorem support_iff (N M : Nat) :
    (∃ hist : Fin M → Fin (N+1), ∀ t, ∃ u, hist u = t) ↔ N+1 ≤ M := by
  constructor
  · rintro ⟨hist,h⟩
    have le := (List.nodup_finRange (N+1)).length_le_of_subset
      (l₂ := (List.finRange M).map hist) (by
        intro t _
        obtain ⟨u,e⟩ := h t
        exact List.mem_map.mpr ⟨u,List.mem_finRange _,e⟩)
    simpa using le
  · intro le
    refine ⟨fun i => ⟨min i.val N,by omega⟩,?_⟩
    intro t
    exact ⟨⟨t.val,by omega⟩,Fin.ext (show min t.val N = t.val from Nat.min_eq_left (by omega))⟩

theorem fair_cannot_last (M : Nat) : ¬ ∀ N, uniformHit N M := by
  intro h
  have b := (uniform_min M).2 M (h M)
  have large : M < 2^M := by
    clear b h
    induction M with
    | zero => decide
    | succ M ih => rw [Nat.pow_succ]; omega
  omega
end Distinction.Fresh
