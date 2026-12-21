import Gain
namespace TopTwo
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def touch (P : Profile) (s : Committee) :=
  (P.filter fun e => hit s e.1 || hit s e.2).length

def allTriples := (triples 8).map fun s => (1,s)

private theorem rows :
    (List.range 8).all (fun i => (List.range 8).all (fun j =>
      i == j || (mass allTriples (touch [(i,j)]) == 36))) = true := by decide +kernel

private theorem total_touch (P : Profile) (hv : valid 8 P = true) :
    mass allTriples (touch P) = 36*P.length := by
  induction P with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨i,j⟩
    simp [valid] at hv
    have a := List.all_eq_true.mp rows i (List.mem_range.mpr hv.1.1.1)
    have b := List.all_eq_true.mp a j (List.mem_range.mpr hv.1.1.2)
    have c : mass allTriples (touch [(i,j)]) = 36 := by simpa [hv.1.2] using b
    have ht : valid 8 t = true := by simpa [valid] using hv.2
    have eq : touch ((i,j)::t) = fun s => touch [(i,j)] s + touch t s := by
      funext s
      simp only [touch,show (i,j)::t = [(i,j)] ++ t from rfl,
        List.filter_append,List.length_append]
    rw [eq,mass_add,c,ih ht,List.length_cons]
    omega

private theorem some_large (f : Committee → Nat) (N : Nat)
    (hf : mass allTriples f = 36*N) :
    ∃ s ∈ triples 8, 9*N ≤ 14*f s := by
  apply Classical.byContradiction
  intro no
  have aux (l : List Committee) (hl : ∀ s ∈ l, s ∈ triples 8) :
      14*mass (l.map fun s => (1,s)) f + l.length ≤ 9*N*l.length := by
    induction l with
    | nil => simp [mass]
    | cons s t ih =>
      have a : 14*f s < 9*N := Nat.lt_of_not_ge (fun h => no ⟨s,hl s (by simp),h⟩)
      have b := ih (fun u hu => hl u (by simp [hu]))
      simp only [mass,List.map_cons,List.sum_cons,Nat.one_mul,List.length_cons,
        Nat.mul_add,Nat.mul_one] at b ⊢
      omega
  have v := aux (triples 8) (fun _ h => h)
  unfold allTriples at hf
  rw [hf,show (triples 8).length = 56 by decide +kernel] at v
  omega

/-- On every profile some triple keeps at least 9/14 of the total before
deducting each challenger's own loss, simultaneously. -/
theorem coverage (P : Profile) (hv : valid 8 P = true) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false →
      9*P.length ≤ 14*(score P S c + lost P S c) := by
  obtain ⟨S,hs,h⟩ := some_large _ _ (total_touch P hv)
  refine ⟨S,hs,?_⟩
  intro c _ ho
  rw [conservation P S c ho]
  exact h

/-- It suffices to bound the three largest cells in each row of ordered counts.
The threshold depends only on the electorate size. -/
theorem spread (P : Profile) (hv : valid 8 P = true)
    (h : ∀ c < 8, ∀ s ∈ triples 8, hit s c = false →
      266 * lost P s c ≤ 31 * P.length + 13) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false →
      10*P.length ≤ 19*score P S c := by
  obtain ⟨S,hs,hS⟩ := coverage P hv
  refine ⟨S,hs,?_⟩
  intro c hc ho
  have := hS c hc ho
  have := h c hc S hs ho
  omega
#print axioms coverage
#print axioms spread
end TopTwo
