import Init

namespace TopTwo

abbrev Ballot := Nat × Nat
abbrev Profile := List Ballot
abbrev Committee := Nat × Nat × Nat

def valid (m : Nat) (P : Profile) : Bool :=
  P.all fun (i,j) => i < m && j < m && i != j

def hit (S : Committee) (i : Nat) : Bool :=
  i == S.1 || i == S.2.1 || i == S.2.2

def forced (S : Committee) (c : Nat) (e : Ballot) : Bool :=
  hit S e.1 || (e.1 != c && hit S e.2)

def score (P : Profile) (S : Committee) (c : Nat) : Nat :=
  (P.filter (forced S c)).length

def triples (m : Nat) : List Committee :=
  (List.range m).flatMap fun i =>
    (List.range m).flatMap fun j =>
      ((List.range m).filter fun k => i < j && j < k).map fun k => (i,j,k)

theorem triples_spec (m i j k : Nat) :
    (i,j,k) ∈ triples m ↔ i < j ∧ j < k ∧ k < m := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, _, c, ⟨hc, hab, hbc⟩, rfl, rfl, rfl⟩
    exact ⟨hab,hbc,hc⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨i, by omega, j, by omega, k, ⟨h3,h1,h2⟩, rfl,rfl,rfl⟩

def outsiders (m : Nat) (S : Committee) :=
  (List.range m).filter fun c => !(hit S c)

def obstruction (m cap : Nat) (P : Profile) : Bool :=
  (triples m).all fun S => (outsiders m S).any fun c => score P S c ≤ cap

def five (a b c d e : Nat) : Profile :=
  [(a,b),(a,c),(b,c),(b,d),(c,d),(c,e),(d,e),(d,a),(e,a),(e,b)]

def eight : Profile :=
  [(0,1),(1,2),(2,0),(0,1),(1,2),(2,0),(0,1),(1,2),(2,0)] ++ five 3 4 5 6 7

def nine : Profile :=
  [(2,0),(2,0),(2,0),(6,0),(6,0),(7,6),(7,6),(7,6)] ++ five 1 3 4 5 8

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem obstruction_spec {m cap : Nat} {P : Profile} (h : obstruction m cap P = true)
    (i j k : Nat) (hi : i < j) (hj : j < k) (hk : k < m) :
    ∃ c < m, hit (i,j,k) c = false ∧ score P (i,j,k) c ≤ cap := by
  have a := List.all_eq_true.mp h _ ((triples_spec m i j k).mpr ⟨hi,hj,hk⟩)
  simpa [outsiders, List.any_eq_true, and_assoc] using a

theorem eight_upper :
    valid 8 eight = true ∧ eight.length = 19 ∧
    ∀ i j k, i < j → j < k → k < 8 →
      ∃ c < 8, hit (i,j,k) c = false ∧ score eight (i,j,k) c ≤ 10 :=
  ⟨by decide, by decide, obstruction_spec (by decide +kernel : obstruction 8 10 eight = true)⟩

theorem nine_obstruction :
    valid 9 nine = true ∧ nine.length = 18 ∧
    ∀ i j k, i < j → j < k → k < 9 →
      ∃ c < 9, hit (i,j,k) c = false ∧ score nine (i,j,k) c ≤ 9 :=
  ⟨by decide, by decide, obstruction_spec (by decide +kernel : obstruction 9 9 nine = true)⟩

#print axioms eight_upper
#print axioms nine_obstruction
end TopTwo
