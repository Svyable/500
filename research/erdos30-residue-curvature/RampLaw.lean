import Lean
/-! Exact discrete second difference of the triangular ramp used in the
all-N Sidon smoothing argument. This is an arithmetic lifting constraint,
not a Sidon coefficient theorem. -/
namespace RampLaw

def ramp (H d : Int) : Int := if 0 ≤ d ∧ d < H then H-d else 0

def impulse (t a : Int) : Int := if t = a then 1 else 0

/-- Only the start, successor and expiry-successor produce curvature. -/
theorem ramp_second (H d : Int) (hH : 1 ≤ H) :
    ramp H d - 2*ramp H (d-1) + ramp H (d-2) =
      H*impulse d 0 - (H+1)*impulse d 1 + impulse d (H+1) := by
  unfold ramp impulse
  split <;> split <;> split <;> split <;> split <;> split <;> omega

def field (H : Int) (marks : List Int) (t : Int) : Int :=
  match marks with
  | [] => 0
  | a :: as => ramp H (t-a) + field H as t

def count (marks : List Int) (t : Int) : Int :=
  match marks with
  | [] => 0
  | a :: as => impulse t a + count as t

theorem impulse_shift (t a d : Int) :
    impulse (t-a) d = impulse (t-d) a := by
  unfold impulse
  split <;> split <;> omega

/-- In a genuine ramp field, curvature determines the start indicators
through an exact local recurrence. Repeated marks are allowed. -/
theorem field_second (H : Int) (marks : List Int) (t : Int) (hH : 1 ≤ H) :
    field H marks t - 2*field H marks (t-1) + field H marks (t-2) =
      H*count marks t - (H+1)*count marks (t-1) + count marks (t-H-1) := by
  induction marks with
  | nil => simp [field, count]
  | cons a as ih =>
    have ha := ramp_second H (t-a) hH
    rw [impulse_shift t a 0, impulse_shift t a 1, impulse_shift t a (H+1)] at ha
    have e1 : t-a-1 = t-1-a := by omega
    have e2 : t-a-2 = t-2-a := by omega
    have e3 : t-(H+1) = t-H-1 := by omega
    rw [e1,e2,e3, Int.sub_zero] at ha
    simp only [field, count, Int.mul_add]
    omega

/-- Outside the three translated start coordinates, discrete curvature vanishes. -/
theorem curvature_zero (H : Int) (marks : List Int) (t : Int) (hH : 1 ≤ H)
    (h0 : count marks t = 0) (h1 : count marks (t-1) = 0)
    (h2 : count marks (t-H-1) = 0) :
    field H marks t - 2*field H marks (t-1) + field H marks (t-2) = 0 := by
  rw [field_second H marks t hH, h0,h1,h2]
  omega

theorem count_zero_residue (marks : List Int) (q r t : Int)
    (hm : ∀ a ∈ marks, a % q = r) (ht : t % q ≠ r) :
    count marks t = 0 := by
  induction marks with
  | nil => rfl
  | cons a as ih =>
    have hna : t ≠ a := by
      intro h
      subst t
      exact ht (hm a (by simp))
    have hi := ih (fun b hb => hm b (by simp [hb]))
    simp [count, impulse, hna, hi]

theorem expiry_residue (H q t : Int) (hm : H % q = 0) :
    (t-H-1) % q = (t-1) % q := by
  rw [show t-H-1 = (t-1)-H by omega, Int.sub_emod, hm,
    Int.sub_zero, Int.emod_emod]

/-- If H is a multiple of q, each residue field has curvature only on
its own time class or the next time class. -/
theorem residue_curvature (H q r t : Int) (marks : List Int)
    (hH : 1 ≤ H) (hmod : H % q = 0)
    (hm : ∀ a ∈ marks, a % q = r)
    (h0 : t % q ≠ r) (h1 : (t-1) % q ≠ r) :
    field H marks t - 2*field H marks (t-1) + field H marks (t-2) = 0 := by
  exact curvature_zero H marks t hH
    (count_zero_residue marks q r t hm h0)
    (count_zero_residue marks q r (t-1) hm h1)
    (count_zero_residue marks q r (t-H-1) hm (by simpa [expiry_residue H q t hmod]))

/-- At a time whose predecessor has a different residue, the curvature
is exactly H times the number of marks starting now. -/
theorem start_recovery (H q r t : Int) (marks : List Int)
    (hH : 1 ≤ H) (hmod : H % q = 0)
    (hm : ∀ a ∈ marks, a % q = r) (h1 : (t-1) % q ≠ r) :
    field H marks t - 2*field H marks (t-1) + field H marks (t-2) =
      H*count marks t := by
  rw [field_second H marks t hH, count_zero_residue marks q r (t-1) hm h1,
    count_zero_residue marks q r (t-H-1) hm (by simpa [expiry_residue H q t hmod])]
  omega

#print axioms residue_curvature
#print axioms start_recovery

/-- The equal-residue lift of a single scalar ramp is not an actual
residue ramp decomposition. Even arbitrary repeated marks cannot realize it. -/
theorem uniform_split_not_liftable :
    ¬ ∃ marks : List Int, (∀ a ∈ marks, a % 3 = 1) ∧
      (∀ t, 3 * field 3 marks t = field 3 [0] t) := by
  intro h
  rcases h with ⟨marks, hm, he⟩
  have hc := residue_curvature 3 3 1 0 marks (by decide) (by decide)
    hm (by decide) (by decide)
  have ha := he 0
  have hb := he (-1)
  have hd := he (-2)
  have ea : field 3 [0] 0 = 3 := by decide
  have eb : field 3 [0] (-1) = 0 := by decide
  have ed : field 3 [0] (-2) = 0 := by decide
  rw [ea] at ha
  rw [eb] at hb
  rw [ed] at hd
  have h1 : (0 : Int)-1 = -1 := by decide
  have h2 : (0 : Int)-2 = -2 := by decide
  rw [h1,h2] at hc
  omega

#print axioms uniform_split_not_liftable

/-- A linearly reconstructed field must have zero curvature on any three
consecutive times not influenced by start or expiry impulses. -/
theorem ghost_control :
    let ghost : Int → Int := fun t => if t = 5 then 1 else 0
    ghost 5 - 2*ghost 4 + ghost 3 ≠ 0 := by decide

#print axioms ramp_second
#print axioms impulse_shift
#print axioms field_second
#print axioms curvature_zero
#print axioms ghost_control
end RampLaw
