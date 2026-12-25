module
public import Tensor

@[expose] public section

namespace Erdos600

theorem enumeration (n : Nat) :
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

-- D and E are the degree gains multiplied by the denominator.
-- Either the second strictly increases or both clear the midpoint.
private theorem rounded_pair {P q n d e : Nat} (hn : 0 < n) (hq : 2*P ≤ q)
    (lo : P*n ≤ q*d) (next : P*n*n + 2*(q*d) ≤ (n+1)*(q*e)) :
    2*(P*n + P) ≤ q*d + q*e := by
  by_cases up : d < e
  · have t := Nat.mul_le_mul_left q (show d+1 ≤ e from up)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  have le := Nat.mul_le_mul_left q (show e ≤ d by omega)
  have bound := Nat.le_trans next (Nat.mul_le_mul_left (n+1) le)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n (q*d)] at bound
  have mid : P*n + P ≤ q*d := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul]
    omega
  have mid' : P*n + P ≤ q*e := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
    rw [Nat.mul_comm (n+1) (q*e)] at next
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  omega

/-- Erdős 80. At density p/q ≤ 1/4, two extra vertices cost at most
two extra pages. Counts in A are oriented, and level r allows r-1 pages. -/
theorem two_step_density {p q n r : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (hq : 4*p ≤ q) (dense : 2*p*n*n ≤ q*A r n) :
    2*p*(n+2)*(n+2) ≤ q*A (r+2) (n+2) := by
  obtain ⟨d,da,db⟩ := degree_step hn hr (maximum_A r n).1 (maximum_A _ _)
  obtain ⟨e,ea,eb⟩ := degree_step (by omega : 0 < n+1) (by omega : 2 ≤ r+1)
    (maximum_A (r+1) (n+1)).1 (maximum_A _ _)
  have lo := Nat.le_trans dense (Nat.mul_le_mul_left q da)
  rw [Nat.mul_left_comm q n d, Nat.mul_comm n (q*d)] at lo
  have h := Nat.le_of_mul_le_mul_right lo hn
  have b := Nat.mul_le_mul_left q db
  have c := Nat.mul_le_mul_left q eb
  have f := Nat.mul_le_mul_left q ea
  rw [Nat.mul_add, Nat.mul_left_comm q 2 d] at b
  rw [Nat.mul_add, Nat.mul_left_comm q 2 e] at c
  rw [Nat.mul_left_comm q (n+1) e] at f
  change q*A (r+1) (n+1) + 2*(q*e) ≤ q*A (r+2) (n+2) at c
  have gain := rounded_pair hn (by omega : 2*(2*p) ≤ q) h
    (show 2*p*n*n + 2*(q*d) ≤ (n+1)*(q*e) by omega)
  rw [Nat.mul_add (2*p) n 2, Nat.add_mul, Nat.mul_add (2*p*n) n 2,
    Nat.mul_add (2*p*2) n 2, Nat.mul_right_comm (2*p) 2 n]
  omega

/-- Preserve density up to the quarter threshold at every even offset.
This cross-product formulation does not require a density parameter. -/
theorem even_density {n r : Nat} (hn : 0 < n) (hr : 2 ≤ r) (k : Nat) :
    min (2*A r n) (n*n) * (n+2*k) * (n+2*k) ≤
      2*(n*n)*A (r+2*k) (n+2*k) := by
  let p := min (2*A r n) (n*n)
  have base : 2*p*n*n ≤ 4*(n*n)*A r n := by
    calc
      _ ≤ 2*(2*A r n)*n*n := by
        exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right n
          (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)))
      _ = (2*2)*(n*n)*A r n := by ac_rfl
      _ = _ := rfl
  have iter (j : Nat) :
      2*p*(n+2*j)*(n+2*j) ≤ 4*(n*n)*A (r+2*j) (n+2*j) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc n, ← Nat.add_assoc r]
      exact two_step_density (by omega) (by omega)
        (Nat.mul_le_mul_left 4 (Nat.min_le_right _ _)) ih
  have res := iter k
  rw [Nat.mul_assoc 2 p, Nat.mul_assoc 2 (p * (n+2*k)),
    show 4 = 2*2 from rfl, Nat.mul_assoc 2 2, Nat.mul_assoc 2 (2*(n*n))] at res
  exact Nat.le_of_mul_le_mul_left res (by decide : 0 < 2)

/-- Least feasible level, offset by one from the minimum book size. -/
def LeastLevel (p q n r : Nat) : Prop :=
  2 ≤ r ∧ 2*p*n*n ≤ q*A r n ∧ ∀ s, 2 ≤ s → 2*p*n*n ≤ q*A s n → r ≤ s

/-- A jump of two or more must be followed by a nonincrease. -/
theorem jump_recovery {p q n r s t : Nat} (hn : 0 < n) (hq : 4*p ≤ q)
    (a : LeastLevel p q n r) (b : LeastLevel p q (n+1) s)
    (c : LeastLevel p q (n+2) t) (jump : r+2 ≤ s) : t ≤ s := by
  have low := a.1
  have := b.1
  exact Nat.le_trans (c.2.2 (r+2) (by omega) (two_step_density hn low hq a.2.1)) jump

#print axioms two_step_density
#print axioms even_density
#print axioms jump_recovery
#print axioms inverse_step
end Erdos600
