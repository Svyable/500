module
public import Init
@[expose] public section

namespace Eight

/-- Two sides with n labels each. -/
abbrev V (n : Nat) := Bool × Fin n

/-- Cubic bipartite graph with the three neighbors numbered locally.
After arrival from u, the two exits at v other than u are also numbered. -/
structure Graph (n : Nat) where
  E : V n → V n → Prop
  symm : ∀ {u v}, E u v → E v u
  side : ∀ {u v}, E u v → v.1 = !u.1
  start : V n → Fin 3 → V n
  adj : ∀ x i, E x (start x i)
  inj : ∀ x i j, start x i = start x j → i = j
  turn : V n → V n → Fin 2 → V n
  exit : ∀ {u v}, E u v → ∀ i, E v (turn u v i) ∧ u ≠ turn u v i
  distinct : ∀ {u v}, E u v → ∀ i j, turn u v i = turn u v j → i = j
  cover : ∀ {u v w}, E u v → E v w → u ≠ w → ∃ i, turn u v i = w

variable {n : Nat} (G : Graph n)

/-- A simple cycle of k edges (used only for k ≥ 4), starting at an arbitrary vertex. -/
def Cycle (k : Nat) : Prop :=
  ∃ p : Nat → V n, p 0 = p k ∧ (∀ i, i < k → G.E (p i) (p (i+1))) ∧
    ∀ i j, i < j → j < k → p i ≠ p j

/-- Below 98 vertices, a cubic bipartite graph avoiding 4, 8 and 16
must contain a hexagon. No connectedness assumption. -/
theorem hexagon (G : Graph n) (hn : 0 < n) (small : 2*n < 98)
    (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8) (h16 : ¬ Cycle G 16) : Cycle G 6 :=
  sorry

end Eight
