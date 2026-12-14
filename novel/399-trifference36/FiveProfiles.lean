namespace ParallelBlock
def fourMissing : List Nat := [15,27,29,30,57,75,77,78,83,85,86,90,99,102]

def translateMask (m t : Nat) : Nat :=
  (List.range 9).foldl (fun r j =>
    if m.testBit j then
      r + 2^(((j%3+t%3)%3) + 3*((j/3+t/3)%3))
    else r) 0

set_option maxHeartbeats 0 in
theorem allFourMissing :
    ((List.range 512).filter (fun m =>
      ((List.range 9).filter m.testBit).length == 4)).all (fun m =>
        (List.range 9).any (fun t => fourMissing.contains (translateMask m t))) = true := by
  decide +kernel

-- a,b are the top two occupancies. The remaining occupancies are
-- bounded by four if no three classes contain five words each.
theorem sevenOutside (a b : Nat) (rest : List Nat)
    (total : a + b + rest.sum = 28)
    (eight : a ≤ 7) (no66 : b ≤ 5) (no75 : a = 7 → b ≤ 4)
    (no555 : ∀ n ∈ rest, n ≤ 4) :
    7 ≤ 2 + rest.length := by
  have bound (l : List Nat) (h : ∀ n ∈ l, n ≤ 4) :
      l.sum ≤ 4 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.forall_mem_cons] at h
      specialize ih h.2
      simp only [List.length_cons,List.sum_cons]
      omega
  have := bound rest no555
  omega

-- Direct elimination of the five profiles, with only the 555 search as input.
def fiveProfiles : List (List Nat) :=
  [[6,5,5,5,5,2], [6,5,5,5,4,3], [6,5,5,4,4,4],
   [5,5,5,5,5,3], [5,5,5,5,4,4]]
theorem killFive (p : List Nat) (hp : p ∈ fiveProfiles)
    (no555 : (p.filter (fun n => decide (5 ≤ n))).length ≤ 2) : False := by
  have heavy : ∀ q ∈ fiveProfiles, 3 ≤ (q.filter (fun n => decide (5 ≤ n))).length := by
    decide
  exact (by omega : ¬ 3 ≤ (p.filter (fun n => decide (5 ≤ n))).length) (heavy p hp)
#print axioms allFourMissing
#print axioms sevenOutside
#print axioms killFive
end ParallelBlock
