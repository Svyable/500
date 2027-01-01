import SharedUnit

/-!
A simulation at each site need not combine into a legal joint simulation.
Here both menus face the same global budget and the same local cap.
-/

namespace Warning.SharedCap
open Warning.Witness

variable {I A B : Type} {d K p n : Nat}

/-- A one-site comparison sees the smaller of the two budgets. -/
def Sitewise (d K : Nat) (s : List I) (f : Fin p → I → A) (g : Fin p → I → B) : Prop :=
  ∀ i ∈ s, Local (min d K) (fun q => f q i) (fun q => g q i)

private theorem component (s : List I) (x : Out I A d) (i : I) (hi : i ∈ s) :
    (x i).val.length ≤ cost s x := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    · have := ih h
      omega

private theorem cost_at_most (s : List I) (y : Out I B d) (r : Nat)
    (h : ∀ i ∈ s, (y i).val.length ≤ r) : cost s y ≤ s.length*r := by
  induction s with
  | nil => simp [cost]
  | cons i s ih =>
    rw [cost_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun j hj => h j (by simp [hj])) (h i (by simp))

/-- Local simulations can always be chosen to use at most one option
per label. Only the active sites require a simulation. -/
theorem joint_necessary (s : List I) (nd : s.Nodup) (f : Fin p → I → A) (g : Fin p → I → B)
    (sites : Sitewise d K s f g) (bad : Fails d K s f g) :
    K < min s.length K * min p (min d K) := by
  obtain ⟨t,ts,dt,tk,h⟩ := upper s nd f g bad
  obtain ⟨x,hx,_,no⟩ := (failure_iff _ _ _).mp h
  have choice (i : I) : ∃ l : {l : List B // l.length ≤ d},
      l.val.length ≤ min p (min d K) ∧
      (i ∈ t → ∀ q, f q i ∈ (x i).val → g q i ∈ l.val) := by
    by_cases hi : i ∈ t
    · by_cases small : p ≤ min d K
      · let l := (List.finRange p).map (fun q => g q i)
        have len : l.length = p := by simp [l]
        exact ⟨⟨l,by omega⟩,by simp only; omega,fun _ q _ =>
          List.mem_map.mpr ⟨q,List.mem_finRange q,rfl⟩⟩
      · have cap : (x i).val.length ≤ min d K :=
          Nat.le_min.mpr ⟨(x i).property,Nat.le_trans (component t x i hi) hx⟩
        obtain ⟨l,hl,sub⟩ := sites i (ts hi) _ cap
        exact ⟨⟨l,by omega⟩,by simp only; omega,fun _ => sub⟩
    · exact ⟨⟨[],Nat.zero_le _⟩,Nat.zero_le _,fun h => False.elim (hi h)⟩
  let y : Out I B d := fun i => Classical.choose (choice i)
  have spec := fun i => Classical.choose_spec (choice i)
  apply Nat.lt_of_not_ge
  intro le
  apply no
  refine ⟨y,?_,fun q i hi => (spec i).2 hi q⟩
  have len := Nat.le_min.mpr ⟨dt.length_le_of_subset ts,tk⟩
  exact Nat.le_trans (cost_at_most t y _ (fun i _ => (spec i).1))
    (Nat.le_trans (Nat.mul_le_mul_right _ len) le)

private theorem cost_succ (x : Out Nat A d) (n : Nat) :
    cost (List.range (n+1)) x = cost (List.range n) x + (x n).val.length := by
  simp [cost,List.range_succ]

private def prefixAttack (hd : 0 < d) (K : Nat) : Out Nat Nat d :=
  fun i => if i < K then ⟨[0],hd⟩ else ⟨[],Nat.zero_le _⟩

private theorem prefix_cost (hd : 0 < d) (K n : Nat) :
    cost (List.range n) (prefixAttack hd K) = min n K := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost_succ,ih]
    by_cases h : n < K <;> simp [prefixAttack,h] <;> omega

private theorem prefix_lower (y : Out Nat Nat d) (K n r : Nat)
    (h : ∀ i, i < n → i < K → r ≤ (y i).val.length) :
    min n K * r ≤ cost (List.range n) y := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    rw [cost_succ]
    by_cases small : n < K
    · rw [show min (n+1) K = min n K + 1 by omega,Nat.succ_mul]
      exact Nat.add_le_add prev (h n (by omega) small)
    · rw [show min (n+1) K = min n K by omega]
      omega

/-- Exact criterion for a purely joint obstruction on n sites and p plans. -/
theorem joint_iff (p d K n : Nat) :
    (∃ f g : Fin p → Nat → Nat, Sitewise d K (List.range n) f g ∧
      Fails d K (List.range n) f g) ↔ K < min n K * min p (min d K) := by
  constructor
  · rintro ⟨f,g,sites,bad⟩
    simpa only [List.length_range] using joint_necessary _ List.nodup_range f g sites bad
  · intro h
    let r := min p (min d K)
    have hr : 0 < r := by
      apply Nat.lt_of_not_ge
      intro hz
      have eq : min p (min d K) = 0 := by omega
      rw [eq,Nat.mul_zero] at h
      omega
    have hn : 0 < n := by
      by_cases a : n = 0
      · simp [a] at h
      · omega
    have hd : 0 < d := by omega
    have hk : 0 < K := by omega
    refine ⟨uniform,capped r,?_,?_⟩
    · intro i _ _ _
      exact ⟨List.range r,by rw [List.length_range]; omega,
        fun q _ => List.mem_range.mpr (by change min q.val (r-1) < r; omega)⟩
    · apply (failure_iff _ _ _).mpr
      refine ⟨prefixAttack hd K,by rw [prefix_cost]; omega,?_,?_⟩
      · exact fun q => ⟨0,List.mem_range.mpr hn,by simp [uniform,prefixAttack,hk]⟩
      · rintro ⟨y,hy,sim⟩
        apply Nat.not_le_of_lt h
        apply Nat.le_trans _ hy
        apply prefix_lower
        intro i hi hk'
        have sub : List.range r ⊆ (y i).val := by
          intro a ha
          have lt := List.mem_range.mp ha
          have eq : min a (r-1) = a := by omega
          simpa only [capped,eq] using sim ⟨a,by omega⟩ i (List.mem_range.mpr hi)
            (by simp [uniform,prefixAttack,hk'])
        have low := List.nodup_range.length_le_of_subset sub
        rw [List.length_range] at low
        exact low

end Warning.SharedCap
