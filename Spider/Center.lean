module

public import Spider.TwoLeg

@[expose] public section

namespace Patterson
open Mixed
set_option maxHeartbeats 5000000

-- One short leaf and two legs of length three. The other legs fit between
-- 2 and 3m+3. The latter label places the missing weight 3m+1 on the leaf.
def center (m : Nat) : Lab := fun i =>
  match i with
  | 0 => 2
  | 1 => 3*m+3
  | 2 => 3*m+7
  | 3 => 0
  | 4 => 3*m+6
  | 5 => 3*m+4
  | 6 => 1
  | _ => 3*m+5

private theorem eight {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3)
    (p4 : P 4) (p5 : P 5) (p6 : P 6) (p7 : P 7) : ∀ i, i≤7 → P i := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem rescue (m : Nat) : Hit 1 (2+m) 3 2 := by
  have o : Outer 1 2 m 3 2 (center m) := by
    constructor
    · simp [center]
    · decide
    · apply eight <;> simp [center] <;> omega
    · suffices ∀ i, i≤7 → ∀ j, j≤7 → center m i=center m j → i=j from
        fun i j hi hj => this i hi j hj
      apply eight <;> apply eight <;> simp [center] <;> omega
    · suffices ∀ i, i≤7 → 0<i → m*3<weight 1 3 (center m) i from
        fun i pi hi => this i hi pi
      apply eight <;> simp [weight,parent,dist,center] <;> omega
    · suffices ∀ i, i≤7 → ∀ j, j≤7 → 0<i → 0<j →
          weight 1 3 (center m) i=weight 1 3 (center m) j → i=j from
        fun i j pi pj hi hj => this i hi j hj pi pj
      apply eight <;> apply eight <;> simp [weight,parent,dist,center] <;> omega
  obtain ⟨f,g,z⟩ := insert (by decide) o
  exact ⟨_,g.complement,by rw [z 2 (by decide)]; simp [center]; omega⟩
