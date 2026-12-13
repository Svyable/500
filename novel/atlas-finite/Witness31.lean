import Shortening

namespace Atlas.Tri

/-- Data from Agentic Information Theory, 7 Dec 2026, T10_31.txt.
    Digits are read least significant first. -/
def ids := [0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,
  21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,
  42471,44466,47434,49394,50424,54571,55747,57111]

def witness : Table := fun r i => ⟨(ids[r]?.getD 0 / 3^i) % 3, Nat.mod_lt _ (by decide)⟩

def test (A : Table) (n d : Nat) :=
  (List.range n).all fun z => (List.range z).all fun y => (List.range y).all fun x =>
    (List.range d).any fun i =>
      A x i != A y i && A x i != A z i && A y i != A z i

theorem test_sound {A : Table} {n d : Nat} (h : test A n d = true) :
    Code A (List.range n) (List.range d) := by
  simp only [test,List.all_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    bne_iff_ne] at h
  refine ⟨List.nodup_range, List.nodup_range, ?_⟩
  intro x hx y hy z hz xy xz yz
  simp only [List.mem_range] at hx hy hz ⊢
  have order : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega
  rcases order with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  all_goals
    obtain ⟨i,hi,⟨p,q⟩,r⟩ := (fun {x y z : Nat} (p : y < z) (q : x < y) (u : z < n) => h z u y p x q) b a (by omega)
    exact ⟨i,hi,by unfold rainbow; omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem lower31 : Code witness (List.range 31) (List.range 10) := by
  apply test_sound
  decide +kernel

#print axioms lower31
end Atlas.Tri
