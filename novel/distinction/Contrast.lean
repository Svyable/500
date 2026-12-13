import Joint
set_option autoImplicit false

namespace Distinction.Joint
variable {X : Type} {k N : Nat}

-- Without transport, an initial segment can be shared at different times.
private theorem least (u : Fin k → Nat) (hk : 0 < k) : ∃ a, ∀ b, u a ≤ u b := by
  have aux : ∀ n, ∀ a, u a = n → ∃ c, ∀ b, u c ≤ u b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a e
      by_cases h : ∃ b, u b < n
      · obtain ⟨b,hb⟩ := h
        exact ih _ hb b rfl
      · exact ⟨a,fun b => Nat.le_of_not_gt (fun lt => h ⟨b,by omega⟩)⟩
  exact aux _ ⟨0,hk⟩ rfl

theorem independent_lower (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (hk : 0 < k) (rise : Rising T seed S N) (endpoints : Terminal T seed N)
    (l : List X) (cover : ∀ x, x ∈ l) : N+k ≤ l.length := by
  let last := fun b => orbit T (seed b) N
  obtain ⟨a,small⟩ := least (fun b => S (last b)) hk
  let path := orbit T (seed a)
  have nd : (((List.range N).map path) ++ ((List.finRange k).map last)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj ne eq
      have si := List.mem_range.mp hi
      have sj := List.mem_range.mp hj
      have same : S (orbit T (seed a) i) = S (orbit T (seed a) j) := congrArg S eq
      by_cases lt : i < j
      · have := earlier T seed S rise a i j lt (by omega)
        omega
      · have := earlier T seed S rise a j i (by omega) (by omega)
        omega
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne eq => ne (endpoints _ _ eq)) (List.nodup_finRange k))
    · intro x hx y hy eq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      have e : S (path i) < S (last b) := Nat.lt_of_lt_of_le
        (earlier T seed S rise a i N (List.mem_range.mp hi) (Nat.le_refl _)) (small b)
      exact Nat.ne_of_lt e (congrArg S eq)
  have bound := nd.length_le_of_subset (l₂ := l) (fun {_} _ => cover _)
  simpa using bound

def PlainFits (k N budget : Nat) :=
  ∃ (X : Type) (l : List X) (T : X → X) (seed : Fin k → X) (S : X → Nat),
    l.length ≤ budget ∧ (∀ x, x ∈ l) ∧ Rising T seed S N ∧ Terminal T seed N

theorem plain_budget (k N budget : Nat) (hk : 0 < k) :
    PlainFits k N budget ↔ N+k ≤ budget := by
  constructor
  · rintro ⟨_,l,T,seed,S,sz,cover,rise,ends⟩
    exact Nat.le_trans (independent_lower T seed S hk rise ends l cover) sz
  · intro sz
    let seed := fun a : Fin k => (⟨a.val,by omega⟩ : Fin (N+k))
    let T := fun x : Fin (N+k) => (⟨min (N+k-1) (x.val+1),by omega⟩ : Fin (N+k))
    have value (a : Fin k) (i : Nat) (h : i ≤ N) :
        (orbit T (seed a) i).val = a.val + i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have v := ih (by omega)
        change min (N+k-1) ((orbit T (seed a) i).val+1) = _
        omega
    refine ⟨Fin (N+k),List.finRange _,T,seed,Fin.val,by simpa, List.mem_finRange,?_,?_⟩
    · intro a i hi
      rw [value a i (by omega),value a (i+1) hi]
      omega
    · intro a b e
      have eq := congrArg Fin.val e
      rw [value a N (by omega),value b N (by omega)] at eq
      exact Fin.ext (by omega)

theorem constant_budget (k N budget : Nat) (hk : 0 < k) :
    Fits k N (fun _ => ()) budget ↔ k*(N+1) ≤ budget := by
  rw [exact_budget k N hk]
  have aux (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l <;> simp_all
  simp [visits,aux]

theorem strict_separation (k N : Nat) (hk : 1 < k) (hn : 0 < N) :
    PlainFits k N (N+k) ∧ ¬ Fits k N (fun _ => ()) (N+k) := by
  rw [plain_budget k N _ (by omega),constant_budget k N _ (by omega)]
  have a := Nat.mul_lt_mul_of_pos_right hk hn
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem alternating_example :
    Fits 2 5 (fun i => i % 2) 6 ∧ ¬ Fits 2 5 (fun i => i % 2) 5 := by
  have h (z : Nat) : (visits (fun i => i % 2) z 6).length ≤ 3 := by
    by_cases h0 : z = 0
    · subst z; decide
    by_cases h1 : z = 1
    · subst z; decide
    have nil : visits (fun i => i % 2) z 6 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have e := (List.mem_filter.mp hi).2
      simp at e
      omega
    simp [nil]
  constructor
  · apply (exact_budget 2 5 (by decide) _ 6).mpr
    intro z
    change 2 * (visits (fun i => i % 2) z 6).length ≤ 6
    have := h z
    omega
  · intro ex
    have := (exact_budget 2 5 (by decide) _ 5).mp ex 0
    exact (by decide : ¬ 2 * (visits (fun i => i % 2) 0 6).length ≤ 5) this
end Distinction.Joint

namespace Distinction.Joint
-- The observation itself may already be a clock.
theorem visible_clock (k N budget : Nat) (hk : 0 < k) :
    Fits k N (fun i => i) budget ↔ k ≤ budget := by
  rw [exact_budget _ _ hk]
  have aux (n z : Nat) :
      (visits (fun i => i) z n).length = if z < n then 1 else 0 := by
    induction n with
    | zero => simp [visits]
    | succ n ih =>
      rw [count_step, ih]
      split <;> split <;> split <;> omega
  constructor
  · intro h
    have a := h 0
    simpa [aux] using a
  · intro h z
    rw [aux]
    split <;> simp [h]
end Distinction.Joint
