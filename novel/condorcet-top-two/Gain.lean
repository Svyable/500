import Transfer

namespace TopTwo
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-- In a one-triangle triple, challenge from the predecessor. In a
two-triangle triple, challenge from the missing triangle vertex. -/
def challenger (s : Committee) :=
  if s.2.1 < 3 then 3 - (s.1 + s.2.1) else (s.1+2)%3

def forward (e : Ballot) : Bool := e.1 < 3 && 3 ≤ e.2
def reverseArc (e : Ballot) : Bool :=
  e.1 < 3 && e.2 < 3 && e.2 == (e.1+2)%3

def bonus (P : Profile) :=
  16*(P.filter forward).length + 43*(P.filter back).length + 40*(P.filter reverseArc).length

def nominal (P : Profile) (s : Committee) := score P s (challenger s)

private theorem gain_table :
    (List.range 8).all (fun i => (List.range 8).all fun j =>
      i == j || (mass schedule (nominal [(i,j)]) == 150 + bonus [(i,j)])) = true := by
  decide +kernel

private theorem gain_one (e : Ballot) (h : valid 8 [e] = true) :
    mass schedule (nominal [e]) = 150 + bonus [e] := by
  obtain ⟨i,j⟩ := e
  simp [valid] at h
  have a := List.all_eq_true.mp gain_table i (List.mem_range.mpr h.1.1)
  have b := List.all_eq_true.mp a j (List.mem_range.mpr h.1.2)
  simpa [h.2] using b

/-- Exact for every valid eight-candidate profile. -/
theorem gain_identity (P : Profile) (h : valid 8 P = true) :
    mass schedule (nominal P) = 150*P.length + bonus P := by
  induction P with
  | nil =>
    have eq : nominal [] = value [] := by funext s; rfl
    rw [eq,identity [] h]
    rfl
  | cons e t ih =>
    have a : valid 8 [e] = true ∧ valid 8 t = true := by
      simpa [valid] using h
    have eq : nominal (e::t) = fun s => nominal [e] s + nominal t s := by
      funext s
      simp only [nominal,score,show e::t = [e] ++ t from rfl,List.filter_append,List.length_append]
    rw [eq,mass_add,gain_one e a.1,ih a.2]
    change _ = 150*([e] ++ t).length + bonus ([e] ++ t)
    simp only [bonus,List.filter_append,List.length_append,Nat.mul_add,List.length_singleton]
    omega

def lost (P : Profile) (s : Committee) (i : Nat) :=
  (P.filter fun e => e.1 == i && hit s e.2).length

def penalty (P : Profile) (s : Committee) :=
  ((outsiders 8 s).map fun c => lost P s c - lost P s (challenger s)).foldr max 0

private theorem conservation (P : Profile) (s : Committee) (i : Nat) (hi : hit s i = false) :
    score P s i + lost P s i = (P.filter fun e => hit s e.1 || hit s e.2).length := by
  induction P with
  | nil => rfl
  | cons e t ih =>
    unfold score lost at *
    by_cases a : e.1 = i
    · cases b : hit s e.2 <;> simp [List.filter_cons,forced,a,hi,b] <;> omega
    · cases b : hit s e.1 <;> cases d : hit s e.2 <;>
        simp [List.filter_cons,forced,a,b,d] <;> omega

private theorem outside : schedule.all (fun p => !(hit p.2 (challenger p.2))) = true := by
  decide +kernel

private theorem member_max {n : Nat} {l : List Nat} (h : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons x t ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

private theorem average (l : List (Nat × Committee)) (f g : Committee → Nat)
    (h : ∀ p ∈ l, 285*f p.2 + 1 ≤ mass l f + 285*g p.2 - mass l g)
    (hl : mass l (fun _ => 1) = 285) : False := by
  have aux (u : List (Nat × Committee)) (hu : ∀ p ∈ u, p ∈ l) :
      285*mass u f + (1+mass l g)*mass u (fun _ => 1) ≤
      mass l f * mass u (fun _ => 1) + 285*mass u g := by
    induction u with
    | nil => simp [mass]
    | cons p t ih =>
      have a : 285*f p.2 + (1+mass l g) ≤ mass l f + 285*g p.2 := by
        have := h p (hu p (by simp))
        omega
      have b := Nat.mul_le_mul_right p.1 a
      rw [Nat.add_mul, Nat.add_mul (mass l f), Nat.mul_assoc, Nat.mul_assoc 285 (g p.2),
          Nat.mul_comm (f p.2) p.1,Nat.mul_comm (g p.2) p.1] at b
      have d := ih (fun q hq => hu q (by simp [hq]))
      simp only [mass,List.map_cons,List.sum_cons,Nat.mul_one,Nat.mul_add] at b d ⊢
      omega
  have := aux l (fun _ h' => h')
  rw [hl,Nat.add_mul] at this
  omega

/-- One committee, simultaneously for every outsider. No conditions on the
split, pair totals, directions, or cross-block counts. -/
theorem unrestricted (P : Profile) (hv : valid 8 P = true) :
    ∃ S ∈ triples 8, ∀ c < 8, hit S c = false →
      150*P.length + bonus P ≤ 285 * score P S c + mass schedule (penalty P) := by
  rw [← gain_identity P hv]
  apply Classical.byContradiction
  intro hn
  refine average schedule (nominal P) (penalty P) ?_ tally
  intro p hp
  have hs : p.2 ∈ triples 8 := by
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp h).1
  have hc : hit p.2 (challenger p.2) = false := by
    simpa using List.all_eq_true.mp outside p hp
  apply Classical.byContradiction
  intro bad
  apply hn
  refine ⟨p.2,hs,?_⟩
  intro c h ho
  have hmem : c ∈ outsiders 8 p.2 := by simp [outsiders,h,ho]
  have hle : lost P p.2 c - lost P p.2 (challenger p.2) ≤ penalty P p.2 :=
    member_max (List.mem_map.mpr ⟨c,hmem,rfl⟩)
  have h1 := conservation P p.2 c ho
  have h2 := conservation P p.2 _ hc
  unfold nominal at *
  omega
#print axioms gain_identity
#print axioms unrestricted
end TopTwo
