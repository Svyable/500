import Init
set_option autoImplicit false
namespace Distinction
variable {X : Type}

-- 5. A transport P x y b says that one allowed motion from x to y
-- reverses the poles iff b. Include compositions and inverses.
structure Transport (X : Type) where
  P : X → X → Bool → Prop
  refl : ∀ x, P x x false
  inv : ∀ x y b, P x y b → P y x b
  comp : ∀ x y z b c, P x y b → P y z c → P x z (b ^^ c)

def Orients (A : Transport X) (f : X → Bool) :=
  ∀ x y b, A.P x y b → f y = (f x ^^ b)

-- A connected system permits consistent orientation exactly when
-- no allowed closed motion swaps the poles.
theorem orient_iff (A : Transport X) (o : X) (reach : ∀ x, ∃ b, A.P o x b) :
    (∃ f, Orients A f) ↔ ¬ A.P o o true := by
  constructor
  · rintro ⟨f,h⟩ p
    have e := h o o true p
    cases hfo : f o <;> simp [hfo] at e
  · intro no
    let f := fun x => Classical.choose (reach x)
    have hf (x) : A.P o x (f x) := Classical.choose_spec (reach x)
    refine ⟨f, ?_⟩
    intro x y b p
    have loop := A.comp o y o _ _ (A.comp o x y _ _ (hf x) p) (A.inv o y _ (hf y))
    have eq : ∀ a c : Bool, A.P o o (a ^^ c) → c = a := by
      intro a c
      cases a <;> cases c <;> simp [no]
    exact eq _ _ loop

theorem opposite_orientation (A : Transport X) (f : X → Bool) (h : Orients A f) :
    Orients A (fun x => !(f x)) := by
  intro x y b e
  change (!f y) = ((!f x) ^^ b)
  rw [h x y b e]
  cases f x <;> cases b <;> rfl

-- Rotations move the azimuth but preserve the chosen pole.
def rotate (x : Bool × Bool) := (x.1, !x.2)
def reflectPole (x : Bool × Bool) := (!x.1, x.2)
theorem axial_model (x : Bool × Bool) :
    rotate x ≠ x ∧ (rotate x).1 = x.1 ∧ (reflectPole x).1 ≠ x.1 := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

-- 10. Observations induce a pseudometric. Separation is the precise
-- additional condition for a metric.
def dist : List (X → Bool) → X → X → Nat
  | [], _, _ => 0
  | f :: fs, x, y => (if f x = f y then 0 else 1) + dist fs x y

theorem dist_symm (fs : List (X → Bool)) (x y : X) : dist fs x y = dist fs y x := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [dist, ih, eq_comm (a := f x) (b := f y)]

theorem triangle (fs : List (X → Bool)) (x y z : X) :
    dist fs x z ≤ dist fs x y + dist fs y z := by
  induction fs with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    simp only [dist]
    cases f x <;> cases f y <;> cases f z <;> simp <;> omega

theorem indistinguishable (fs : List (X → Bool)) (x y : X) :
    dist fs x y = 0 ↔ ∀ f ∈ fs, f x = f y := by
  induction fs with
  | nil => simp [dist]
  | cons f fs ih =>
    simp only [dist, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    by_cases e : f x = f y <;> simp [e]

theorem metric_iff (fs : List (X → Bool)) :
    (∀ x y, dist fs x y = 0 ↔ x = y) ↔
    (∀ x y, (∀ f ∈ fs, f x = f y) → x = y) := by
  simp only [indistinguishable]
  exact ⟨fun h x y => (h x y).mp, fun h x y => ⟨h x y, fun e f _ => congrArg f e⟩⟩

theorem same_separation_different_scale :
    dist [id] false true = 1 ∧ dist [id,id] false true = 2 ∧
    dist [fun _ => false] false true = 0 := by decide

end Distinction
