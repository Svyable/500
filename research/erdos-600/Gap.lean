import Tensor

namespace Erdos600

private theorem enumeration (n : Nat) :
    ∃ (V : Type) (L : List V), L.length = n ∧ L.Nodup ∧ ∀ x, x ∈ L := by
  induction n with
  | zero => exact ⟨Empty,[],rfl,.nil,fun x => nomatch x⟩
  | succ n ih =>
    obtain ⟨V,L,rfl,nd,all⟩ := ih
    refine ⟨Option V,none :: L.map some,by simp,?_,?_⟩
    · exact List.pairwise_cons.mpr ⟨by simp,List.pairwise_map.mpr
        (List.Pairwise.imp (by simp) nd)⟩
    rintro (_ | x)
    · simp
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,all x,rfl⟩)

private theorem zero_count (n r : Nat) : Realized n r 0 := by
  obtain ⟨V,L,rfl,nd,all⟩ := enumeration n
  let G : V → V → Prop := fun _ _ => False
  refine ⟨V,L,G,rfl,nd,all,fun _ h => h,fun {_ _} h => h,fun _ _ h => h.elim,?_⟩
  have h (x : V) : deg G L x = 0 := List.countP_eq_zero.mpr (by simp [G])
  have rows (T : List V) : (T.map (deg G L)).sum = 0 := by
    induction T with
    | nil => rfl
    | cons x T ih => simp [h,ih]
  exact rows L

private theorem bounded {n r m : Nat} (h : Realized n r m) : m ≤ n*n := by
  obtain ⟨V,L,G,rfl,_,_,_,_,_,rfl⟩ := h
  have rows (T : List V) : (T.map (deg G L)).sum ≤ T.length * L.length := by
    induction T with
    | nil => simp
    | cons x T ih =>
      have h : deg G L x ≤ L.length := List.countP_le_length
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact rows L

theorem exists_maximum (n r : Nat) : ∃ m, Maximum n r m := by
  have finite (b : Nat) :
      ∃ m, Realized n r m ∧ m ≤ b ∧ ∀ k, k ≤ b → Realized n r k → k ≤ m := by
    induction b with
    | zero => exact ⟨0,zero_count n r,Nat.le_refl _,fun _ h _ => h⟩
    | succ b ih =>
      by_cases h : Realized n r (b+1)
      · exact ⟨_,h,Nat.le_refl _,fun _ le _ => le⟩
      obtain ⟨m,hm,le,top⟩ := ih
      refine ⟨m,hm,by omega,?_⟩
      intro k hk hr
      have ne : k ≠ b+1 := fun e => h (e ▸ hr)
      exact top k (by omega) hr
  obtain ⟨m,hm,_,top⟩ := finite (n*n)
  exact ⟨m,hm,fun k h => top k (bounded h) h⟩

/-- Twice the maximum number of edges in an admissible graph at level r.
Thus A r n = 2(e(n,r) - 1) in the problem's threshold convention. -/
noncomputable def A (r n : Nat) := Classical.choose (exists_maximum n r)

theorem maximum_A (r n : Nat) : Maximum n r (A r n) :=
  Classical.choose_spec (exists_maximum n r)

/-- A finite dichotomy with no asymptotic premises. -/
theorem gap_or_density {r C N M : Nat} (hr : 2 ≤ r) (hn : 0 < N) (hm : N ≤ M)
    (start : N*C < A r N) :
    (∃ m, N < m ∧ m ≤ M ∧ A r m + C < A (r+1) m) ∨
    M*(M+1) + M*((N*(N+1))*C) ≤ (N*(N+1))*A r M := by
  by_cases h : ∃ m, N < m ∧ m ≤ M ∧ A r m + C < A (r+1) m
  · exact .inl h
  exact .inr (window (F := A r) (H := A (r+1)) hn hm
    (fun n _ _ => recurrence hr (maximum_A r n).1 (maximum_A _ _))
    (fun n i j => Nat.le_of_not_lt fun k => h ⟨n,i,j,k⟩) start)

/-- Only the known subquadratic upper bound remains an input. -/
theorem gap_of_sparse {r : Nat} (hr : 2 ≤ r)
    (sparse : ∀ D N : Nat, ∃ M ≥ N, D*A r M < M*(M+1)) :
    ∀ C L : Nat, ∃ m > L, A r m + C < A (r+1) m :=
  graph_gaps hr (maximum_A r) (maximum_A (r+1)) sparse

#print axioms gap_or_density
#print axioms gap_of_sparse
end Erdos600

namespace Erdos600
/-- Inverse threshold form for Erdős 80. An arc target t at the new
order can be met if the old count times n+2 covers n*t. -/
theorem inverse_step {n r t : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (h : n*t ≤ (n+2)*A r n) : t ≤ A (r+1) (n+1) :=
  Nat.le_of_mul_le_mul_left
    (Nat.le_trans h (recurrence hr (maximum_A r n).1 (maximum_A _ _))) hn

#print axioms inverse_step
end Erdos600
