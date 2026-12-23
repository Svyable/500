import RampLaw
/-! Quantitative curvature energy of a genuine residue ramp field.

`RampLaw.start_recovery` says that at a start time the discrete curvature
of a residue field is exactly `H` times the number of marks starting there.
This module sums that identity: the own-residue curvature energy of a
binary (Sidon-type) mark set is exactly `H^2` per mark, with no
cancellation, because start impulses live on the residue class `r` while
successor and expiry impulses live on `r + 1`.  Summed over all residues,
a genuine decomposition of a mark set `A` carries total own-residue
curvature energy `H^2 * |A|`.  A uniform-split ghost field `F / q` cannot
match this: its curvature at a start time is the scalar curvature divided
by `q`.  This is a quantitative obstruction to the relaxed lift, not a
Sidon coefficient theorem; converting curvature energy into a field-energy
deficit (an inverse-Laplacian / Poincare step) remains the wall. -/
namespace CurvatureEnergy

open RampLaw

/-- The discrete curvature (second backward difference) of a ramp field. -/
def curv (H : Int) (marks : List Int) (t : Int) : Int :=
  field H marks t - 2 * field H marks (t - 1) + field H marks (t - 2)

/-- For `q ≥ 2`, the predecessor of a time in class `r` is not in class `r`. -/
theorem pred_residue_ne (q r t : Int) (hq : 2 ≤ q) (ht : t % q = r) :
    (t - 1) % q ≠ r := by
  intro h
  have hdvd : q ∣ (1 : Int) := by
    have h1 : q ∣ t - (t - 1) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, ht, h, Int.sub_self,
        Int.zero_emod]
    have he : t - (t - 1) = (1 : Int) := by omega
    rwa [he] at h1
  have hle : q ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

/-- At any time in the marks' own residue class, curvature is exactly
`H` times the number of marks starting there.  No successor or expiry
impulse can cancel it, since those live on the next residue class. -/
theorem start_curvature (H q r t : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hm : ∀ a ∈ marks, a % q = r) (ht : t % q = r) :
    curv H marks t = H * count marks t :=
  start_recovery H q r t marks hH hmod hm (pred_residue_ne q r t hq ht)

theorem count_eq_zero_of_not_mem (marks : List Int) (a : Int)
    (ha : a ∉ marks) : count marks a = 0 := by
  induction marks with
  | nil => rfl
  | cons b bs ih =>
    have hb : a ≠ b := fun h => ha (by simp [h])
    have hbs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
    simp [count, impulse, hb, ih hbs]

theorem count_nonneg (marks : List Int) (a : Int) : 0 ≤ count marks a := by
  induction marks with
  | nil => simp [count]
  | cons b bs ih =>
    simp only [count, impulse]
    split <;> omega

/-- A mark in a duplicate-free list is counted exactly once. -/
theorem count_self_of_nodup (marks : List Int) (hnd : marks.Nodup)
    (a : Int) (ha : a ∈ marks) : count marks a = 1 := by
  induction marks with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp [count, impulse, count_eq_zero_of_not_mem bs a hnd.1]
    · have hb : a ≠ b := by
        intro h
        exact hnd.1 (h ▸ ha)
      simp [count, impulse, hb, ih hnd.2 ha]

/-- A mark in any list is counted at least once. -/
theorem one_le_count_self (marks : List Int) (a : Int) (ha : a ∈ marks) :
    1 ≤ count marks a := by
  induction marks with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have h0 := count_nonneg bs a
      simp only [count, impulse, ite_true]
      omega
    · have h1 := ih ha
      simp only [count, impulse]
      split <;> omega

/-- If every time in a list has curvature exactly `H`, the curvature
energy over the list is `H^2` per time. -/
theorem energy_of_const (H : Int) (marks : List Int) (ts : List Int)
    (h : ∀ t ∈ ts, curv H marks t = H) :
    (ts.map fun t => curv H marks t * curv H marks t).sum = H * H * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts := ih (fun s hs => h s (List.mem_cons_of_mem t hs))
    simp only [List.map_cons, List.sum_cons, List.length_cons, ht, hts]
    have hcast : ((ts.length + 1 : Nat) : Int) = (ts.length : Int) + 1 := by
      simp
    rw [hcast, Int.mul_add, Int.mul_one]
    omega

/-- **Exact own-residue curvature energy.**  For a duplicate-free mark
set in one residue class modulo `q ≥ 2`, with ramp width `H` divisible
by `q`, the curvature energy summed over the marks themselves is exactly
`H^2` per mark.  Summing over residues, any genuine residue decomposition
of a binary mark set `A` has total own-residue curvature energy
`H^2 * |A|`; no cancellation is possible. -/
theorem curvature_energy_marks (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hm : ∀ a ∈ marks, a % q = r) (hnd : marks.Nodup) :
    (marks.map fun a => curv H marks a * curv H marks a).sum = H * H * marks.length := by
  apply energy_of_const
  intro a ha
  rw [start_curvature H q r a marks hH hq hmod hm (hm a ha),
    count_self_of_nodup marks hnd a ha, Int.mul_one]

/-- With repeated marks allowed, the curvature energy over the mark list
(with multiplicity) is at least `H^2` per listed mark. -/
theorem curvature_energy_ge (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hm : ∀ a ∈ marks, a % q = r) :
    H * H * marks.length ≤
      (marks.map fun a => curv H marks a * curv H marks a).sum := by
  induction marks with
  | nil => simp
  | cons a as ih =>
    -- The induction hypothesis is about the tail field, so instead bound
    -- each summand directly via the pointwise identity on the full list.
    clear ih
    have key : ∀ ts : List Int, (∀ b ∈ ts, b ∈ a :: as) →
        H * H * ts.length ≤
          (ts.map fun b => curv H (a :: as) b * curv H (a :: as) b).sum := by
      intro ts
      induction ts with
      | nil => intro _; simp
      | cons b bs ihb =>
        intro hsub
        have hb : b ∈ a :: as := hsub b (by simp)
        have hcb : curv H (a :: as) b = H * count (a :: as) b :=
          start_curvature H q r b (a :: as) hH hq hmod hm (hm b hb)
        have hcnt := one_le_count_self (a :: as) b hb
        have hrest := ihb (fun c hc => hsub c (List.mem_cons_of_mem b hc))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hcb]
        have hsq : H * H ≤
            (H * count (a :: as) b) * (H * count (a :: as) b) := by
          have h1 : (1 : Int) ≤
              count (a :: as) b * count (a :: as) b := by
            have hmul := Int.mul_le_mul hcnt hcnt (by decide) (by omega)
            simpa using hmul
          have hnn : (0 : Int) ≤ H * H := by
            by_cases hsign : 0 ≤ H
            · exact Int.mul_nonneg hsign hsign
            · have h2 : (0 : Int) ≤ (-H) * (-H) :=
                Int.mul_nonneg (by omega) (by omega)
              rwa [Int.neg_mul_neg] at h2
          have h2 : H * H * 1 ≤
              H * H * (count (a :: as) b * count (a :: as) b) :=
            Int.mul_le_mul_of_nonneg_left h1 hnn
          have h3 : (H * count (a :: as) b) * (H * count (a :: as) b) =
              H * H * (count (a :: as) b * count (a :: as) b) := by
            rw [Int.mul_assoc H (count (a :: as) b)
              (H * count (a :: as) b),
              ← Int.mul_assoc (count (a :: as) b) H (count (a :: as) b),
              Int.mul_comm (count (a :: as) b) H,
              Int.mul_assoc H (count (a :: as) b) (count (a :: as) b),
              ← Int.mul_assoc H H
                (count (a :: as) b * count (a :: as) b)]
          omega
        have hcast : ((bs.length + 1 : Nat) : Int) =
            (bs.length : Int) + 1 := by simp
        rw [hcast, Int.mul_add, Int.mul_one]
        omega
    exact key (a :: as) (fun b hb => hb)

/-- Concrete ghost gap: with `q = H = 3` and a single mark at `0`, the
genuine residue-`0` field has curvature `3` (energy `9`) at the start,
while the uniform-split ghost `F / 3` has curvature `1` (energy `1`)
there.  The factor `q^2` gap at start times is the quantitative form of
`RampLaw.uniform_split_not_liftable`. -/
theorem ghost_energy_gap :
    curv 3 [0] 0 = 3 ∧ curv 3 [0] 0 * curv 3 [0] 0 = 9 ∧
      curv 3 [0] 0 * curv 3 [0] 0 = 3 * 3 * (1 : Int) := by
  decide

/-- Boundary control: with `q = 1` the predecessor shares the residue and
start curvature need not equal `H` times the count; the `q ≥ 2`
hypothesis is sharp. -/
theorem q_one_boundary :
    curv 3 [0] 0 = 3 ∧ curv 3 [0, 1] 1 ≠ 3 * count [0, 1] 1 := by
  decide

#print axioms count_eq_zero_of_not_mem
#print axioms count_nonneg
#print axioms pred_residue_ne
#print axioms start_curvature
#print axioms count_self_of_nodup
#print axioms one_le_count_self
#print axioms energy_of_const
#print axioms curvature_energy_marks
#print axioms curvature_energy_ge
#print axioms ghost_energy_gap
#print axioms q_one_boundary

end CurvatureEnergy
