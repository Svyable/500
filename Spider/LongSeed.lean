module

public import Spider.TwoLeg

@[expose] public section

namespace Patterson
open Mixed
set_option maxHeartbeats 10000000

-- Two ordinary legs absorb the exceptional first-depth target when n=3.
def longSeed (m : Nat) : Lab := fun i =>
  match i with
  | 0 => 2
  | 1 => 3*m+6
  | 2 => 3
  | 3 => 3*m+5
  | 4 => 4
  | 5 => 3*m+10
  | 6 => 0
  | 7 => 3*m+9
  | 8 => 3*m+7
  | 9 => 1
  | _ => 3*m+8

private theorem eleven {P : Nat → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3)
    (p4 : P 4) (p5 : P 5) (p6 : P 6) (p7 : P 7)
    (p8 : P 8) (p9 : P 9) (p10 : P 10) : ∀ i, i≤10 → P i := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem exception (m : Nat) : Hit 4 (2+m) 3 5 := by
  have o : Outer 4 2 m 3 4 (longSeed m) := by
    constructor
    · simp [longSeed]
    · decide
    · apply eleven <;> simp [longSeed] <;> omega
    · suffices ∀ i, i≤10 → ∀ j, j≤10 → longSeed m i=longSeed m j → i=j from
        fun i j hi hj => this i hi j hj
      apply eleven <;> apply eleven <;> simp [longSeed] <;> omega
    · suffices ∀ i, i≤10 → 0<i → m*3<weight 4 3 (longSeed m) i from
        fun i pi hi => this i hi pi
      apply eleven <;> simp [weight,parent,dist,longSeed] <;> omega
    · suffices ∀ i, i≤10 → ∀ j, j≤10 → 0<i → 0<j →
          weight 4 3 (longSeed m) i=weight 4 3 (longSeed m) j → i=j from
        fun i j pi pj hi hj => this i hi j hj pi pj
      apply eleven <;> apply eleven <;> simp [weight,parent,dist,longSeed] <;> omega
  obtain ⟨f,g,z⟩ := insert (by decide) o
  exact ⟨_,g.complement,by rw [z 5 (by decide)]; simp [longSeed]; omega⟩
