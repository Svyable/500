import Bounds
namespace TopTwo
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- In the 3+5 split, ignore second choices after any triangle first choice. -/
def credit (S : Committee) (e : Ballot) : Bool :=
  hit S e.1 || (decide (3 ≤ e.1) && hit S e.2)

def back (e : Ballot) : Bool := decide (3 ≤ e.1) && decide (e.2 < 3)

def schedule : List (Nat × Committee) :=
  ((triples 8).filter (fun s => s.1 < 3 && 3 ≤ s.2.2)).map
    fun s => (if s.2.1 < 3 then 11 else 4, s)

def mass (l : List (Nat × Committee)) (f : Committee → Nat) : Nat :=
  (l.map fun p => p.1 * f p.2).sum

def value (P : Profile) (S : Committee) := (P.filter (credit S)).length

def per (e : Ballot) (S : Committee) := if credit S e then 1 else 0

theorem tally : mass schedule (fun _ => 1) = 285 := by decide +kernel

private theorem table :
    (List.range 8).all (fun i => (List.range 8).all fun j =>
      i == j || (mass schedule (per (i,j)) == 150 + (if back (i,j) then 43 else 0))) = true := by
  decide +kernel

theorem contribution (e : Ballot) (h : e.1 < 8 ∧ e.2 < 8 ∧ e.1 ≠ e.2) :
    mass schedule (per e) = 150 + (if back e then 43 else 0) := by
  obtain ⟨i,j⟩ := e
  have a := List.all_eq_true.mp table i (List.mem_range.mpr h.1)
  have b := List.all_eq_true.mp a j (List.mem_range.mpr h.2.1)
  have hij : i ≠ j := h.2.2
  simpa [hij] using b

theorem mass_add (l : List (Nat × Committee)) (f g : Committee → Nat) :
    mass l (fun s => f s + g s) = mass l f + mass l g := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

theorem identity (P : Profile) (h : valid 8 P = true) :
    mass schedule (value P) = 150*P.length + 43*(P.filter back).length := by
  induction P with
  | nil =>
    have z : value [] = fun _ => 0 := by funext s; simp [value]
    rw [z]
    have hz (l : List (Nat × Committee)) : mass l (fun _ => 0) = 0 := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [mass] at *; exact ih
    simp [hz]
  | cons e t ih =>
    have he : e.1 < 8 ∧ e.2 < 8 ∧ e.1 ≠ e.2 := by
      simp [valid] at h
      exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩
    have ht : valid 8 t = true := by
      unfold valid at *
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact h.2
    have eq : value (e::t) = fun s => per e s + value t s := by
      funext s
      cases hc : credit s e <;> simp [value,List.filter_cons,per,hc,Nat.add_comm]
    rw [eq,mass_add,contribution e he,ih ht]
    cases hb : back e <;> simp [List.filter_cons,hb] <;> omega

def deficit (P : Profile) (S : Committee) : Nat :=
  ((outsiders 8 S).map (fun c => value P S - score P S c)).foldr max 0

private theorem lower_max {n : Nat} {l : List Nat} (h : n ∈ l) :
    n ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with h' | h'
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

private theorem aggregate (l : List (Nat × Committee)) (f g : Committee → Nat) (n : Nat)
    (h : ∀ p ∈ l, 19*f p.2 + 1 ≤ 10*n + 19*g p.2) :
    19*mass l f + mass l (fun _ => 1) ≤ 10*n*mass l (fun _ => 1) + 19*mass l g := by
  induction l with
  | nil => simp [mass]
  | cons p t ih =>
    have a := Nat.mul_le_mul_left p.1 (h p (by simp))
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm p.1 19,
      Nat.mul_left_comm p.1 19, Nat.mul_comm p.1 (10*n)] at a
    have b := ih (fun q hq => h q (by simp [hq]))
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_one,Nat.mul_add] at a b ⊢
    omega

/-- Arbitrary ballots. Cross-block votes from the five-side fund an exact
budget for the worst support loss of each mixed committee. -/
theorem transfer (P : Profile) (hv : valid 8 P = true)
    (hb : mass schedule (deficit P) ≤ 43*(P.filter back).length + 14) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false →
      10 * P.length ≤ 19 * score P S c := by
  apply Classical.byContradiction
  intro hn
  have h : ∀ p ∈ schedule, 19*value P p.2 + 1 ≤ 10*P.length + 19*deficit P p.2 := by
    intro p hp
    have hs : p.2 ∈ triples 8 := by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
      exact (List.mem_filter.mp hs).1
    apply Classical.byContradiction
    intro hf
    apply hn
    refine ⟨p.2,hs,?_⟩
    intro c hc ho
    have hmem : c ∈ outsiders 8 p.2 := by simp [outsiders,hc,ho]
    have hle : value P p.2 - score P p.2 c ≤ deficit P p.2 :=
      lower_max (List.mem_map.mpr ⟨c,hmem,rfl⟩)
    omega
  have a := aggregate schedule (value P) (deficit P) P.length h
  rw [identity P hv, tally] at a
  omega
#print axioms identity
#print axioms transfer
end TopTwo
