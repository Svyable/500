namespace ParallelBlock
-- Numerical reduction only. The two caps are external finite-search inputs.
theorem occupancy (largest : Nat) (tail : List Nat)
    (total : largest + tail.sum = 28)
    (sorted : ∀ n ∈ tail, n ≤ largest)
    (eight : largest ≤ 7)
    (mixed : largest = 7 → ∀ n ∈ tail, n ≤ 5) :
    5 ≤ 1 + tail.length ∧
    (1 + tail.length = 5 → largest = 6 ∧
      2 ≤ (tail.filter (· == 6)).length) := by
  have bound (k : Nat) (l : List Nat) (h : ∀ n ∈ l, n ≤ k) :
      l.sum ≤ k * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons] at h
      specialize ih h.2
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  by_cases h : largest = 7
  · have := bound 5 tail (mixed h)
    omega
  have cap : ∀ n ∈ tail, n ≤ 6 := fun n hn => Nat.le_trans (sorted n hn) (by omega)
  have b := bound 6 tail cap
  have sharp (l : List Nat) (hl : ∀ n ∈ l, n ≤ 6) :
      l.sum ≤ 5*l.length + (l.filter (· == 6)).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hl
      specialize ih hl.2
      by_cases e : a = 6
      · simp only [e,List.filter_cons,beq_self_eq_true,ite_true,List.length_cons,List.sum_cons]
        omega
      · simp [e]
        omega
  have := sharp tail cap
  by_cases e : largest = 6
  · omega
  have := bound 5 tail (fun n hn => Nat.le_trans (sorted n hn) (by omega))
  omega
#print axioms occupancy
end ParallelBlock
