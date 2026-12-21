import Table
namespace Matching

noncomputable def eight : Game := cert.game

theorem exact_value : value eight = 39929274737248 := cert.ok

theorem optimal : Plays eight 39929274737248 := by
  rw [← exact_value]
  exact tight eight

theorem upper {s : Nat} (h : Plays eight s) :
    s ≤ 39929274737248 := by
  rw [← exact_value]
  exact sound h

theorem strict_bound {s : Nat} (h : Plays eight s) :
    1000000 * s < 812856 * (8 * 3777 * 40320 * 40320) :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (upper h)) (by decide)

theorem weighted (seeds : List (Nat × Nat))
    (h : ∀ p ∈ seeds, Plays eight p.2) :
    (seeds.map (fun p => p.1 * p.2)).sum ≤
      (seeds.map Prod.fst).sum * 39929274737248 := by
  induction seeds with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (upper (h p (by simp))))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

#print axioms exact_value
#print axioms optimal
#print axioms upper
#print axioms strict_bound
#print axioms weighted
end Matching
