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

open scoped BigOperators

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
  all_goals simp at h
  all_goals decide

/-- At the two off-support coordinates of Eto's W'_2, the weights are
opposites. Therefore no strict diagonal monomial-weight degeneration
can eliminate both. This does not rule out general restrictions. -/
theorem opposite_pair_no_pruning :
    ¬ ∃ a b : ℤ, 0 < score a b 1 ∧ 0 < score a b 5 := by
  rintro ⟨a, b, h₁, h₂⟩
  simp [score, dx, dy] at h₁ h₂
  omega

/-- Coordinatewise support of `(X₂ + δ(e₀₁₀₁+e₁₀₁₀))^⊗n` when δ ≠ 0.
This is the support predicate only, not a new tensor API. -/
def PowerSupport {n : ℕ} (i i' j j' : Fin n → Fin 2) : Prop :=
  ∀ t, (i t = i' t ∧ j t = j' t) ∨
    (i t = j t ∧ i' t = j' t ∧ i t ≠ i' t)

/-- Scalar coordinate of Uδ, with the diagonal grouping fixed explicitly. -/
def binaryCoeff (δ : ℚ) (i i' j j' : Fin 2) : ℚ :=
  if i = i' ∧ j = j' then 1
  else if i = j ∧ i' = j' ∧ i ≠ i' then δ else 0

/-- Exact support of each factor for δ ≠ 0. -/
theorem binaryCoeff_ne_zero_iff (δ : ℚ) (hδ : δ ≠ 0) (i i' j j' : Fin 2) :
    binaryCoeff δ i i' j j' ≠ 0 ↔
      (i = i' ∧ j = j') ∨ (i = j ∧ i' = j' ∧ i ≠ i') := by
  by_cases hd : i = i' ∧ j = j'
  · simp [binaryCoeff, hd]
  · by_cases hp : i = j ∧ i' = j' ∧ i ≠ i'
    · rw [binaryCoeff, ite_eq_right hd, ite_eq_left hp]
      exact ⟨fun _ => Or.inr hp, fun _ => hδ⟩
    · rw [binaryCoeff, ite_eq_right hd, ite_eq_right hp]
      exact ⟨fun h => (h rfl).elim, fun h => (h.elim hd hp).elim⟩

/-- Actual coefficient of the tensor power, on product alphabets. -/
def powerCoeff (δ : ℚ) {n : ℕ} (i i' j j' : Fin n → Fin 2) : ℚ :=
  ∏ t : Fin n, binaryCoeff δ (i t) (i' t) (j t) (j' t)

/-- The support predicate is the actual rational coefficient's nonvanishing
condition, not merely an abstract overapproximation. -/
theorem powerCoeff_ne_zero_iff (δ : ℚ) (hδ : δ ≠ 0)
    {n : ℕ} (i i' j j' : Fin n → Fin 2) :
    powerCoeff δ i i' j j' ≠ 0 ↔ PowerSupport i i' j j' := by
  simp [powerCoeff, PowerSupport, Finset.prod_ne_zero_iff, binaryCoeff_ne_zero_iff, hδ]

/-- Any pair of product-alphabet labels produces a supported paired entry.
If the labels differ, that entry is an off-support defect. -/
theorem power_paired_entry {n : ℕ} (u v : Fin n → Fin 2) :
    PowerSupport u v u v := by
  intro t
  by_cases h : u t = v t
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr ⟨rfl, rfl, h⟩

/-- Common-alphabet deletion leaves only target-diagonal support precisely
when the retained alphabet has at most one label. -/
theorem power_deletion_iff {n : ℕ} (S : Set (Fin n → Fin 2)) :
    (∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ S, ∀ j' ∈ S,
      PowerSupport i i' j j' → i = i' ∧ j = j') ↔ S.Subsingleton := by
  constructor
  · intro h u hu v hv
    exact (h u hu v hv u hu v hv (power_paired_entry u v)).1
  · intro h i hi i' hi' j hj j' hj' _
    exact ⟨h hi hi', h hj hj'⟩

/-- The opposite defects persist through every tensor power. Even weights
on the entire product alphabet, not just separately on each factor,
cannot separate them while preserving all target-diagonal entries. -/
theorem power_pair_no_pruning {n : ℕ} (u v : Fin n → Fin 2) (huv : u ≠ v) :
    ¬ ∃ f g : (Fin n → Fin 2) → ℤ,
      ∀ i i' j j', PowerSupport i i' j j' → (i ≠ i' ∨ j ≠ j') →
        0 < f i - f i' + g j - g j' := by
  rintro ⟨f, g, h⟩
  have h₁ := h u v u v (power_paired_entry u v) (Or.inl huv)
  have h₂ := h v u v u (power_paired_entry v u) (Or.inl (Ne.symm huv))
  omega

/-- At least one factor gives two distinct product labels, so strict
monomial-weight pruning fails for every positive power. -/
theorem positive_power_no_pruning (n : ℕ) (hn : 0 < n) :
    ¬ ∃ f g : (Fin n → Fin 2) → ℤ,
      ∀ i i' j j', PowerSupport i i' j j' → (i ≠ i' ∨ j ≠ j') →
        0 < f i - f i' + g j - g j' := by
  apply power_pair_no_pruning (fun _ => 0) (fun _ => 1)
  intro h
  have hh : (0 : Fin 2) = 1 := congrFun h ⟨0, hn⟩
  exact (by decide : (0 : Fin 2) ≠ 1) hh

/-- A tensor support with no reverse defect can still fail by a genuinely
three-way cycle: E + N + SW = 0. -/
theorem triple_cycle_no_pruning :
    ¬ ∃ a b : ℤ, 0 < score a b 0 ∧ 0 < score a b 2 ∧ 0 < score a b 5 := by
  rintro ⟨a, b, h₁, h₂, h₃⟩
  simp [score, dx, dy] at h₁ h₂ h₃
  omega
/-- Common-alphabet deletion criterion for the actual rational tensor power. -/
theorem actual_power_deletion_iff (δ : ℚ) (hδ : δ ≠ 0)
    {n : ℕ} (S : Set (Fin n → Fin 2)) :
    (∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ S, ∀ j' ∈ S,
      powerCoeff δ i i' j j' ≠ 0 → i = i' ∧ j = j') ↔ S.Subsingleton := by
  simpa only [powerCoeff_ne_zero_iff δ hδ] using power_deletion_iff S

/-- For every nonzero rational δ and every positive power, the exact
rational support cannot be pruned by strict integer diagonal weights. -/
theorem actual_positive_power_no_pruning (δ : ℚ) (hδ : δ ≠ 0) (n : ℕ) (hn : 0 < n) :
    ¬ ∃ f g : (Fin n → Fin 2) → ℤ,
      ∀ i i' j j', powerCoeff δ i i' j j' ≠ 0 → (i ≠ i' ∨ j ≠ j') →
        0 < f i - f i' + g j - g j' := by
  simpa only [powerCoeff_ne_zero_iff δ hδ] using positive_power_no_pruning n hn

/-- Exact four-bit relation behind the binary adder channel. -/
theorem bit_add_iff (i i' j j' : Fin 2) :
    i.val + j'.val = i'.val + j.val ↔
    (i=i' ∧ j=j') ∨ (i=j ∧ i'=j' ∧ i≠i') := by
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> decide

/-- Coordinatewise addition of two binary words, represented as a ternary word. -/
def pairAdder {n : ℕ} (u v : Fin n → Fin 2) : Fin n → Fin 3 :=
  fun t => ⟨(u t).val + (v t).val, by
    have hu := (u t).isLt
    have hv := (v t).isLt
    omega⟩

/-- A supported entry is exactly a collision in the pair-adder map. -/
theorem adder_collision_iff_support {n : ℕ} (i i' j j' : Fin n → Fin 2) :
    pairAdder i j' = pairAdder i' j ↔ PowerSupport i i' j j' := by
  constructor
  · intro h t
    exact (bit_add_iff (i t) (i' t) (j t) (j' t)).mp
      (congrArg Fin.val (congrFun h t))
  · intro h
    funext t
    apply Fin.ext
    exact (bit_add_iff (i t) (i' t) (j t) (j' t)).mpr (h t)

/-- Paired alphabet deletion with possibly distinct codebooks is equivalent
to zero-error decoding of two users of the binary adder channel. -/
theorem separate_deletion_iff {n : ℕ} (S T : Finset (Fin n → Fin 2)) :
    (∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ T, ∀ j' ∈ T,
      PowerSupport i i' j j' → i = i' ∧ j = j') ↔
    Function.Injective (fun p : (↥S × ↥T) => pairAdder p.1.val p.2.val) := by
  constructor
  · intro h p q hpq
    have hs := (adder_collision_iff_support p.1.val q.1.val q.2.val p.2.val).mp hpq
    obtain ⟨hi,hj⟩ := h p.1.val p.1.property q.1.val q.1.property
      q.2.val q.2.property p.2.val p.2.property hs
    exact Prod.ext (Subtype.ext hi) (Subtype.ext hj.symm)
  · intro h i hi i' hi' j hj j' hj' hs
    have heq := (adder_collision_iff_support i i' j j').mpr hs
    have hp : ((⟨i,hi⟩ : ↥S), (⟨j',hj'⟩ : ↥T)) =
        ((⟨i',hi'⟩ : ↥S), (⟨j,hj⟩ : ↥T)) := h heq
    exact ⟨congrArg (fun p : ↥S × ↥T => p.1.val) hp,
      (congrArg (fun p : ↥S × ↥T => p.2.val) hp).symm⟩

/-- A defect-free pair of codebooks cannot exceed the output alphabet size.
This upper bound is not asserted to be sharp. -/
theorem separate_deletion_bound {n : ℕ} (S T : Finset (Fin n → Fin 2))
    (h : ∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ T, ∀ j' ∈ T,
      PowerSupport i i' j j' → i = i' ∧ j = j') :
    S.card * T.card ≤ 3 ^ n := by
  have hc := Fintype.card_le_of_injective _ ((separate_deletion_iff S T).mp h)
  simpa using hc

/-- Deletion characterization for nonzero rational coefficients, not just a
support overapproximation. -/
theorem actual_separate_deletion_iff (δ : ℚ) (hδ : δ ≠ 0)
    {n : ℕ} (S T : Finset (Fin n → Fin 2)) :
    (∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ T, ∀ j' ∈ T,
      powerCoeff δ i i' j j' ≠ 0 → i = i' ∧ j = j') ↔
    Function.Injective (fun p : (↥S × ↥T) => pairAdder p.1.val p.2.val) := by
  simpa only [powerCoeff_ne_zero_iff δ hδ] using separate_deletion_iff S T

/-- The same cardinal obstruction applies to the actual rational power. -/
theorem actual_separate_deletion_bound (δ : ℚ) (hδ : δ ≠ 0)
    {n : ℕ} (S T : Finset (Fin n → Fin 2))
    (h : ∀ i ∈ S, ∀ i' ∈ S, ∀ j ∈ T, ∀ j' ∈ T,
      powerCoeff δ i i' j j' ≠ 0 → i = i' ∧ j = j') :
    S.card * T.card ≤ 3 ^ n :=
  separate_deletion_bound S T (by simpa only [powerCoeff_ne_zero_iff δ hδ] using h)

#print axioms sector_cover
#print axioms finite_classification
#print axioms feasible_iff
#print axioms blockers_minimal
#print axioms binary_direction
#print axioms opposite_pair_no_pruning

#print axioms power_paired_entry
#print axioms binaryCoeff_ne_zero_iff
#print axioms powerCoeff_ne_zero_iff
#print axioms power_deletion_iff
#print axioms power_pair_no_pruning
#print axioms positive_power_no_pruning
#print axioms triple_cycle_no_pruning
#print axioms actual_power_deletion_iff
#print axioms actual_positive_power_no_pruning

#print axioms bit_add_iff
#print axioms adder_collision_iff_support
#print axioms separate_deletion_iff
#print axioms separate_deletion_bound
#print axioms actual_separate_deletion_iff
#print axioms actual_separate_deletion_bound

end BinarySupportPruning
