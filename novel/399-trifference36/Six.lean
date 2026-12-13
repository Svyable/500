namespace ParallelBlock

-- Index a + 3*b represents (a,b) in the anchor.
def move (j t : Fin 9) : Nat :=
  (j.val % 3 + t.val % 3) % 3 + 3 * ((j.val / 3 + t.val / 3) % 3)

def omissions : List Nat := [7,11,13,14,25,26,28,73,74,76,84,98]

theorem movePermutes : ∀ t i j : Fin 9,
    move i t < 9 ∧ (move i t = move j t → i = j) := by decide +kernel

-- The three omitted indices can be supplied in any order.
set_option maxHeartbeats 0 in
theorem normalizeSix : ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k →
    ∃ t : Fin 9, 2 ^ move i t + 2 ^ move j t + 2 ^ move k t ∈ omissions := by
  decide +kernel

-- External inputs: the eight-word exclusion and the 6+6 exclusion.
theorem spread (largest : Nat) (tail : List Nat)
    (total : largest + tail.sum = 28)
    (eight : largest ≤ 7)
    (pairCap : ∀ n ∈ tail, n ≤ 5) :
    6 ≤ 1 + tail.length := by
  have bound (l : List Nat) (hl : ∀ n ∈ l, n ≤ 5) : l.sum ≤ 5*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons] at hl
      specialize ih hl.2
      simp only [List.sum_cons,List.length_cons]
      omega
  have := bound tail pairCap
  omega

-- The 7+5 exclusion is the additional external input here.
theorem profiles (a b c d e f : Nat)
    (sum : a+b+c+d+e+f = 28)
    (order : a ≥ b ∧ b ≥ c ∧ c ≥ d ∧ d ≥ e ∧ e ≥ f)
    (eight : a ≤ 7) (no66 : b ≤ 5) (no75 : a = 7 → b ≤ 4) :
    [a,b,c,d,e,f] ∈ [[6,5,5,5,5,2], [6,5,5,5,4,3], [6,5,5,4,4,4],
                     [5,5,5,5,5,3], [5,5,5,5,4,4]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true]
  have ha : a = 5 ∨ a = 6 := by omega
  have hb : b = 5 := by omega
  have hc : c = 5 := by omega
  subst b
  subst c
  rcases ha with h|h <;> subst a
  · have hd : d = 5 := by omega
    subst d
    have he : e = 4 ∨ e = 5 := by omega
    rcases he with h|h <;> subst e <;> omega
  · have hd : d = 4 ∨ d = 5 := by omega
    rcases hd with h|h <;> subst d
    · omega
    · have he : e = 4 ∨ e = 5 := by omega
      rcases he with h|h <;> subst e <;> omega

#print axioms movePermutes
#print axioms normalizeSix
#print axioms spread
#print axioms profiles
end ParallelBlock
