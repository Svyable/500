module
public import Mathlib

/-!
# Binary support pruning by separating weights

A finite, independently written sharpening of the off-support weight test in
Tokuhiro Eto, arXiv:2612.39031v1, Remark E.2. It certifies exactly when
strict integer diagonal weights can eliminate the off-support directions
in the binary square. It is not a proof of the spectral comparison (Ageo).
-/

@[expose] public section

namespace BinarySupportPruning

/-- Horizontal coordinate in the eight nonzero signed binary directions. -/
def dx (d : Fin 8) : ℤ :=
  match d.val with
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => -1
  | 5 => -1
  | 6 => 0
  | _ => 1

/-- Vertical coordinate, starting east and proceeding counterclockwise. -/
def dy (d : Fin 8) : ℤ :=
  match d.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => -1
  | 6 => -1
  | _ => -1

def score (a b : ℤ) (d : Fin 8) : ℤ := a * dx d + b * dy d

/-- One integral representative for each open angular sector. -/
def sector (s : Fin 8) : ℤ × ℤ :=
  match s.val with
  | 0 => (2, 1)
  | 1 => (1, 2)
  | 2 => (-1, 2)
  | 3 => (-2, 1)
  | 4 => (-2, -1)
  | 5 => (-1, -2)
  | 6 => (1, -2)
  | _ => (2, -1)

def accepts (s : Fin 8) (d : Fin 8) : Prop :=
  0 < score (sector s).1 (sector s).2 d

instance (s d : Fin 8) : Decidable (accepts s d) := by
  unfold accepts
  infer_instance

/-- A strict positive direction of an arbitrary weight remains positive
in one of eight explicitly bounded integral sectors, including tied cases. -/
theorem sector_cover (a b : ℤ) :
    ∃ s : Fin 8, ∀ d : Fin 8, 0 < score a b d → accepts s d := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · by_cases hab : b ≤ a
      · refine ⟨0, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
      · refine ⟨1, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
    · by_cases hab : -b ≤ a
      · refine ⟨7, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
      · refine ⟨6, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
  · by_cases hb : 0 ≤ b
    · by_cases hab : -a ≤ b
      · refine ⟨2, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
      · refine ⟨3, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
    · by_cases hab : b ≥ a
      · refine ⟨4, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega
      · refine ⟨5, ?_⟩
        intro d hd
        fin_cases d <;> simp [accepts, sector, score, dx, dy] at hd ⊢ <;> omega

/-- Four opposing pairs and eight triples are the minimal blocked supports. -/
def blockers : Finset (Finset (Fin 8)) :=
  {{0, 4}, {1, 5}, {2, 6}, {3, 7},
   {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 3, 6},
   {1, 4, 6}, {1, 4, 7}, {2, 4, 7}, {2, 5, 7}}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A complete finite classification of direction inventories. The decision
uses the Lean kernel, not an external search oracle. -/
theorem finite_classification :
    ∀ S : Finset (Fin 8),
      (∃ s : Fin 8, ∀ d ∈ S, accepts s d) ↔
        ¬ ∃ B ∈ blockers, B ⊆ S := by
  decide +kernel

/-- This is the exact strict feasibility criterion, with no bounded-weight
assumption on its left side. -/
theorem feasible_iff (S : Finset (Fin 8)) :
    (∃ a b : ℤ, ∀ d ∈ S, 0 < score a b d) ↔
      ¬ ∃ B ∈ blockers, B ⊆ S := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨s, hs⟩ := sector_cover a b
    exact (finite_classification S).mp ⟨s, fun d hd => hs d (h d hd)⟩
  · intro h
    obtain ⟨s, hs⟩ := (finite_classification S).mpr h
    exact ⟨(sector s).1, (sector s).2, hs⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every listed obstruction is genuinely minimal: deleting any direction
restores strict separation. -/
theorem blockers_minimal :
    ∀ B ∈ blockers, ∀ d ∈ B,
      ∃ s : Fin 8, ∀ e ∈ B.erase d, accepts s e := by
  decide +kernel

/-- Every binary off-support tensor coordinate produces one of the eight
nonzero directions, in the diagonal grouping (i,i',j,j'). -/
theorem binary_direction (i i' j j' : Fin 2)
    (h : i ≠ i' ∨ j ≠ j') :
    ∃ d : Fin 8, dx d = (i.val : ℤ) - i'.val ∧
      dy d = (j.val : ℤ) - j'.val := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
  all_goals try simp at h
  all_goals decide

/-- At the two off-support coordinates of Eto's W'_2, the weights are
opposites. Therefore no strict diagonal monomial-weight degeneration
can eliminate both. This does not rule out general restrictions. -/
theorem opposite_pair_no_pruning :
    ¬ ∃ a b : ℤ, 0 < score a b 1 ∧ 0 < score a b 5 := by
  rintro ⟨a, b, h₁, h₂⟩
  simp [score, dx, dy] at h₁ h₂
  omega

#print axioms sector_cover
#print axioms finite_classification
#print axioms feasible_iff
#print axioms blockers_minimal
#print axioms binary_direction
#print axioms opposite_pair_no_pruning

end BinarySupportPruning
