import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Proof composition with explicit domains. An edge is a theorem, never a
similarity score. Counterexample lifting is a separate proof obligation. -/
namespace ErdosGen

structure Port where
  State : Type
  admissible : State → Prop

structure Edge (A B : Port) where
  map : A.State → B.State
  sound : ∀ a, A.admissible a → B.admissible (map a)

def Edge.id (A : Port) : Edge A A := ⟨fun a => a, fun _ h => h⟩

def Edge.then {A B C : Port} (f : Edge A B) (g : Edge B C) : Edge A C :=
  ⟨g.map ∘ f.map, fun a ha => g.sound (f.map a) (f.sound a ha)⟩

def Edge.parallel {A B C : Port} (f : Edge A B) (g : Edge A C) :
    Edge A ⟨B.State × C.State, fun x => B.admissible x.1 ∧ C.admissible x.2⟩ :=
  ⟨fun a => (f.map a, g.map a), fun a h => ⟨f.sound a h, g.sound a h⟩⟩

theorem no_source_of_no_target {A B : Port} (e : Edge A B)
    (h : ∀ b, ¬ B.admissible b) : ∀ a, ¬ A.admissible a :=
  fun a ha => h (e.map a) (e.sound a ha)

-- A merely sound projection cannot lift a witness. This interface records the
-- stronger obligation explicitly, and composes independently.
structure Lift (A B : Port) where
  project : Edge A B
  sectionMap : Edge B A
  rightInv : ∀ b, B.admissible b → project.map (sectionMap.map b) = b

theorem Lift.inhabited_iff {A B : Port} (e : Lift A B) :
    (∃ a, A.admissible a) ↔ ∃ b, B.admissible b :=
  ⟨fun ⟨a, ha⟩ => ⟨e.project.map a, e.project.sound a ha⟩,
    fun ⟨b, hb⟩ => ⟨e.sectionMap.map b, e.sectionMap.sound b hb⟩⟩

def Lift.then {A B C : Port} (f : Lift A B) (g : Lift B C) : Lift A C where
  project := f.project.then g.project
  sectionMap := g.sectionMap.then f.sectionMap
  rightInv c hc := by
    change g.project.map (f.project.map (f.sectionMap.map (g.sectionMap.map c))) = c
    rw [f.rightInv _ (g.sectionMap.sound c hc), g.rightInv c hc]

-- A quantified divergence claim is explicit: not a density-one or subsequence claim.
def Diverges (f : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, M < f n

theorem diverges_of_bounded_gap {f g : ℕ → ℝ} (C : ℝ)
    (h : ∀ n, |f n - g n| ≤ C) : Diverges f ↔ Diverges g := by
  constructor
  · intro hf M
    obtain ⟨N, hN⟩ := hf (M + C)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := (abs_le.mp (h n)).2
    linarith
  · intro hg M
    obtain ⟨N, hN⟩ := hg (M + C)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := (abs_le.mp (h n)).1
    linarith

-- Actual useful composition: bounded perturbation followed by a pointwise lower bound.
theorem divergence_spine {f g h : ℕ → ℝ} (C : ℝ)
    (gap : ∀ n, |f n - g n| ≤ C)
    (lower : ∀ n, h n ≤ g n)
    (endp : Diverges h) : Diverges f := by
  apply (diverges_of_bounded_gap C gap).mpr
  intro M
  obtain ⟨N, hN⟩ := endp M
  exact ⟨N, fun n hn => lt_of_lt_of_le (hN n hn) (lower n)⟩

-- Falsifier for the false converse of sound projection.
def EmptyPort : Port := ⟨Unit, fun _ => False⟩
def FullPort : Port := ⟨Unit, fun _ => True⟩
def lossy : Edge EmptyPort FullPort := ⟨id, fun _ _ => trivial⟩
theorem no_lossy_lift : ¬ Nonempty (Lift EmptyPort FullPort) := by
  rintro ⟨l⟩
  exact l.sectionMap.sound () trivial

#print axioms Edge.then
#print axioms Lift.then
#print axioms no_source_of_no_target
#print axioms divergence_spine
#print axioms no_lossy_lift
end ErdosGen
