import CurvatureEnergy
/-! Discrete Poincare / inverse-Laplacian transfer of residue curvature.

The own-residue start curvature energy of a genuine ramp field is
`H^2` per mark (`CurvatureEnergy.curvature_energy_marks`).  Converting
that high-frequency impulse energy into a lower bound on the deviation
field energy `||F_r - F/q||^2` is the wall left by the previous module.

This file proves the sharp comparison that actually exists in discrete
1D: `||Δ² u||₂² ≤ 16 ||u||₂²`, hence
`||u||₂² ≥ (1/16) ||Δ² u||₂²`.  Combined with a uniform start-time
lower bound on the curvature of `q F_r - F`, this yields an unconditional
`Ω(H² |A|)` lower bound on deviation energy.

The same comparison is lossy by a factor of `H` on the triangular ramp:
full curvature energy is `Θ(H²)` while field energy is `Θ(H³)`.  A
single-mark profile realises that gap.  The naive curvature-to-`L²`
Poincare route therefore cannot move the Sidon constant below `2√2/3`.
The remaining wall is a low-frequency comparison that sees the ramp
mass, or a covering argument that charges residue imbalance. -/
namespace PoincareTransfer

open RampLaw
open CurvatureEnergy

/-! ### Integer squares and list energy -/

def l2 : List Int → Int
  | [] => 0
  | x :: xs => x * x + l2 xs

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hx : 0 ≤ -x := by omega
    have := Int.mul_nonneg hx hx
    rwa [Int.neg_mul_neg] at this

theorem l2_nonneg (u : List Int) : 0 ≤ l2 u := by
  induction u with
  | nil => simp [l2]
  | cons x xs ih =>
    simp only [l2]
    have := sq_nonneg x
    omega

theorem sub_sq_expand (x y : Int) :
    2 * (x * x + y * y) - (x - y) * (x - y) = (x + y) * (x + y) := by
  simp [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg,
        Int.mul_comm, Int.add_assoc, Int.add_comm, Int.add_left_comm]
  omega

theorem sub_sq_le (x y : Int) : (x - y) * (x - y) ≤ 2 * (x * x + y * y) := by
  have hid := sub_sq_expand x y
  have hnn := sq_nonneg (x + y)
  have : 0 ≤ 2 * (x * x + y * y) - (x - y) * (x - y) := by rwa [hid]
  omega

/-- Zero-padded first backward differences of a finite window. -/
def diffsAux (prev : Int) : List Int → List Int
  | [] => [0 - prev]
  | x :: xs => (x - prev) :: diffsAux x xs

def diffs (u : List Int) : List Int := diffsAux 0 u

theorem diffsAux_energy_le (prev : Int) (u : List Int) :
    l2 (diffsAux prev u) ≤ 2 * (prev * prev + l2 u) + 2 * l2 u := by
  induction u generalizing prev with
  | nil =>
    simp only [diffsAux, l2]
    have h0 : (0 - prev) * (0 - prev) ≤ 2 * (0 * 0 + prev * prev) :=
      sub_sq_le 0 prev
    have hp := sq_nonneg prev
    omega
  | cons x xs ih =>
    simp only [diffsAux, l2]
    have hhead := sub_sq_le x prev
    have htail := ih x
    have hx := sq_nonneg x
    have hp := sq_nonneg prev
    have hl := l2_nonneg xs
    omega

/-- Sharp `ℓ²` bound for the first difference: `||Δ u||₂² ≤ 4 ||u||₂²`. -/
theorem diffs_energy_le (u : List Int) : l2 (diffs u) ≤ 4 * l2 u := by
  have h := diffsAux_energy_le 0 u
  simp only [diffs] at *
  omega

/-- Sharp `ℓ²` bound for discrete curvature: `||Δ² u||₂² ≤ 16 ||u||₂²`. -/
theorem delta2_energy_le (u : List Int) :
    l2 (diffs (diffs u)) ≤ 16 * l2 u := by
  have h1 := diffs_energy_le (diffs u)
  have h2 := diffs_energy_le u
  omega

/-- Inverse-Laplacian form of the same comparison. -/
theorem poincare_lower (u : List Int) :
    l2 (diffs (diffs u)) ≤ 16 * l2 u :=
  delta2_energy_le u

/-! ### Sharpness: the constant 16 cannot be replaced by 15 -/

/-- Length-13 Nyquist window.  Curvature energy 196 exceeds `15 * 13`. -/
def nyquist13 : List Int :=
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]

theorem nyquist13_energy : l2 nyquist13 = 13 := by decide

theorem nyquist13_curvature : l2 (diffs (diffs nyquist13)) = 196 := by decide

/-- The integer constant 16 is sharp: 15 already fails on `nyquist13`. -/
theorem sixteen_sharp :
    l2 (diffs (diffs nyquist13)) ≤ 16 * l2 nyquist13 ∧
      ¬ l2 (diffs (diffs nyquist13)) ≤ 15 * l2 nyquist13 := by
  decide

/-- Impulse witness: a unit spike has curvature energy 6, well below 16. -/
theorem impulse_curvature : l2 (diffs (diffs [1])) = 6 := by decide

/-! ### Triangular-ramp energy is cubic, curvature energy is quadratic -/

/-- `∑_{k=1}^H k²`, the field energy of a single unnormalized ramp. -/
def rampEnergy : Nat → Int
  | 0 => 0
  | n + 1 => rampEnergy n + ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)

theorem rampEnergy_closed (H : Nat) :
    6 * rampEnergy H = (H : Int) * ((H : Int) + 1) * (2 * (H : Int) + 1) := by
  induction H with
  | zero => simp [rampEnergy]
  | succ n ih =>
    simp only [rampEnergy]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by simp
    rw [Int.mul_add, ih, hcast]
    grind

/-- Full curvature energy of one isolated ramp: start, successor, expiry. -/
def rampCurvEnergy (H : Int) : Int := H * H + (H + 1) * (H + 1) + 1

theorem rampCurvEnergy_eq (H : Int) :
    rampCurvEnergy H = 2 * H * H + 2 * H + 2 := by
  simp only [rampCurvEnergy]
  grind

/-- For every `H ≥ 1`, already `H * rampCurvEnergy H < 16 * rampEnergy H`.
The Poincare lower bound `(1/16) ∑ (Δ² K)²` therefore underestimates the
ramp field energy by a factor growing with `H`. -/
theorem ramp_poincare_lossy (H : Nat) (hH : 1 ≤ H) :
    (H : Int) * rampCurvEnergy (H : Int) < 16 * rampEnergy H := by
  have hcl := rampEnergy_closed H
  have hcu := rampCurvEnergy_eq (H : Int)
  have hH' : (1 : Int) ≤ (H : Int) := by
    exact_mod_cast hH
  have hsq := sq_nonneg (H : Int)
  have hpoly :
      6 * ((H : Int) * rampCurvEnergy (H : Int)) <
        6 * (16 * rampEnergy H) := by
    rw [hcu]
    have hE : 6 * rampEnergy H =
        (H : Int) * ((H : Int) + 1) * (2 * (H : Int) + 1) := hcl
    have hmul : 6 * (16 * rampEnergy H) =
        16 * ((H : Int) * ((H : Int) + 1) * (2 * (H : Int) + 1)) := by
      rw [← hE]
      grind
    rw [hmul]
    grind
  omega

/-- Concrete factor-`H` witness at width `H = 12`. -/
theorem ramp_poincare_lossy_H12 :
    12 * rampCurvEnergy 12 < 16 * rampEnergy 12 ∧
      rampEnergy 12 = 650 ∧ rampCurvEnergy 12 = 314 := by
  decide

/-! ### Windows, padding, and range sums -/

def evalWindow (f : Int → Int) (t0 : Int) : Nat → List Int
  | 0 => []
  | n + 1 => f t0 :: evalWindow f (t0 + 1) n

theorem evalWindow_length (f : Int → Int) (t0 : Int) (n : Nat) :
    (evalWindow f t0 n).length = n := by
  induction n generalizing t0 with
  | zero => rfl
  | succ n ih => simp [evalWindow, ih]

theorem evalWindow_get (f : Int → Int) (t0 : Int) (n i : Nat) (hi : i < n) :
    (evalWindow f t0 n).getD i 0 = f (t0 + (i : Int)) := by
  induction n generalizing t0 i with
  | zero => cases hi
  | succ n ih =>
    cases i with
    | zero => simp [evalWindow]
    | succ i =>
      simp only [evalWindow, List.getD_cons_succ]
      have hi' : i < n := Nat.lt_of_succ_lt_succ hi
      have htime : t0 + 1 + (i : Int) = t0 + ((i + 1 : Nat) : Int) := by omega
      have := ih (t0 + 1) i hi'
      rwa [htime] at this

def sumRange (g : Int → Int) (t0 : Int) : Nat → Int
  | 0 => 0
  | n + 1 => g t0 + sumRange g (t0 + 1) n

theorem sumRange_nonneg (g : Int → Int) (hg : ∀ t, 0 ≤ g t)
    (t0 : Int) (n : Nat) : 0 ≤ sumRange g t0 n := by
  induction n generalizing t0 with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have := hg t0
    have := ih (t0 + 1)
    omega

theorem l2_evalWindow (f : Int → Int) (t0 : Int) (n : Nat) :
    l2 (evalWindow f t0 n) = sumRange (fun t => f t * f t) t0 n := by
  induction n generalizing t0 with
  | zero => simp [evalWindow, l2, sumRange]
  | succ n ih =>
    simp [evalWindow, l2, sumRange, ih]

def d1 (f : Int → Int) (t : Int) : Int := f t - f (t - 1)

def d2 (f : Int → Int) (t : Int) : Int :=
  f t - 2 * f (t - 1) + f (t - 2)

theorem d2_eq_d1 (f : Int → Int) (t : Int) :
    d2 f t = d1 f t - d1 f (t - 1) := by
  have ht : t - 1 - 1 = t - 2 := by omega
  simp only [d2, d1, ht]
  omega

/-- If `f` vanishes strictly to the left of `t0`, the zero-padded first
difference list of the window is the list of `d1` values, including the
final drop after the last sample. -/
theorem diffsAux_evalWindow (f : Int → Int) (t0 prev : Int) (n : Nat)
    (hprev : prev = f (t0 - 1)) :
    diffsAux prev (evalWindow f t0 n) =
      evalWindow (d1 f) t0 n ++ [0 - f (t0 + (n : Int) - 1)] := by
  induction n generalizing t0 prev with
  | zero =>
    simp [evalWindow, diffsAux, hprev]
  | succ n ih =>
    simp only [evalWindow, diffsAux]
    have hd : f t0 - prev = d1 f t0 := by
      simp [d1, hprev]
    rw [hd]
    have hnext : f t0 = f (t0 + 1 - 1) := by simp
    have := ih (t0 + 1) (f t0) hnext
    rw [this]
    have hlast : t0 + 1 + (n : Int) - 1 = t0 + ((n + 1 : Nat) : Int) - 1 := by
      omega
    simp [hlast]

theorem diffs_evalWindow (f : Int → Int) (t0 : Int) (n : Nat)
    (hL : f (t0 - 1) = 0) :
    diffs (evalWindow f t0 n) =
      evalWindow (d1 f) t0 n ++ [0 - f (t0 + (n : Int) - 1)] := by
  simp only [diffs]
  have : (0 : Int) = f (t0 - 1) := hL.symm
  simpa [this] using diffsAux_evalWindow f t0 0 n this

theorem l2_append_singleton (u : List Int) (x : Int) :
    l2 (u ++ [x]) = l2 u + x * x := by
  induction u with
  | nil => simp [l2]
  | cons y ys ih => simp [l2, ih, Int.add_assoc]

theorem d1_right_drop (f : Int → Int) (t0 : Int) (n : Nat)
    (hR : f (t0 + (n : Int)) = 0) :
    0 - f (t0 + (n : Int) - 1) = d1 f (t0 + (n : Int)) := by
  simp [d1, hR]

/-- First-difference energy of a padded window is the range sum of `(d1 f)²`
over the `n+1` possible jump sites. -/
theorem diffs_energy_window (f : Int → Int) (t0 : Int) (n : Nat)
    (hL : f (t0 - 1) = 0) (hR : f (t0 + (n : Int)) = 0) :
    l2 (diffs (evalWindow f t0 n)) =
      sumRange (fun t => d1 f t * d1 f t) t0 (n + 1) := by
  rw [diffs_evalWindow f t0 n hL, l2_append_singleton, l2_evalWindow]
  have hdrop := d1_right_drop f t0 n hR
  rw [hdrop]
  have hsplit : ∀ (g : Int → Int) (s : Int) (m : Nat),
      sumRange g s (m + 1) = sumRange g s m + g (s + (m : Int)) := by
    intro g s m
    induction m generalizing s with
    | zero => simp [sumRange]
    | succ m ih =>
      have hL : sumRange g s (m + 1 + 1) =
          g s + sumRange g (s + 1) (m + 1) := rfl
      have hR : sumRange g s (m + 1) = g s + sumRange g (s + 1) m := rfl
      rw [hL, hR, ih (s + 1)]
      have htime : s + 1 + (m : Int) = s + ((m + 1 : Nat) : Int) := by omega
      rw [htime]
      omega
  rw [hsplit]

/-- Second-difference energy of a twice-padded window. -/
theorem delta2_energy_window (f : Int → Int) (t0 : Int) (n : Nat)
    (hL1 : f (t0 - 1) = 0) (hL2 : f (t0 - 2) = 0)
    (hR1 : f (t0 + (n : Int)) = 0) (hR2 : f (t0 + (n : Int) + 1) = 0) :
    l2 (diffs (diffs (evalWindow f t0 n))) =
      sumRange (fun t => d2 f t * d2 f t) t0 (n + 2) := by
  -- Δ(window f) equals window (d1 f) of length n+1, starting at t0,
  -- because the first sample is f(t0)-f(t0-1)=f(t0) and the last is
  -- 0-f(t0+n-1)=d1(t0+n).
  have hdiff := diffs_evalWindow f t0 n hL1
  have hdrop := d1_right_drop f t0 n hR1
  have hlist : diffs (evalWindow f t0 n) = evalWindow (d1 f) t0 (n + 1) := by
    rw [hdiff, hdrop]
    -- evalWindow (d1) t0 (n+1) = d1 t0 :: evalWindow (d1) (t0+1) n
    -- and evalWindow (d1) t0 n ++ [d1 (t0+n)] 
    -- prove evalWindow g t0 n ++ [g (t0+n)] = evalWindow g t0 (n+1)
    have happ : ∀ (g : Int → Int) (s : Int) (m : Nat),
        evalWindow g s m ++ [g (s + (m : Int))] = evalWindow g s (m + 1) := by
      intro g s m
      induction m generalizing s with
      | zero => simp [evalWindow]
      | succ m ih =>
        simp only [evalWindow, List.cons_append]
        have := ih (s + 1)
        have htime : s + 1 + (m : Int) = s + ((m + 1 : Nat) : Int) := by omega
        rw [htime] at this
        rw [this]
        rfl
    rw [happ]
  rw [hlist]
  -- Now apply first-difference energy to d1 f on a window of length n+1.
  -- Need d1 f (t0-1) = 0 and d1 f (t0+n+1) = 0.
  have hdL : d1 f (t0 - 1) = 0 := by
    have ht : t0 - 1 - 1 = t0 - 2 := by omega
    simp [d1, ht, hL1, hL2]
  have hdR : d1 f (t0 + ((n + 1 : Nat) : Int)) = 0 := by
    have ht : t0 + ((n + 1 : Nat) : Int) = t0 + (n : Int) + 1 := by omega
    have ht2 : t0 + (n : Int) + 1 - 1 = t0 + (n : Int) := by omega
    simp only [d1, ht, ht2, hR1, hR2]
    omega
  have hΔ := diffs_energy_window (d1 f) t0 (n + 1) hdL hdR
  rw [hΔ]
  -- sum of (d1 (d1 f))² = sum of (d2 f)², length n+2
  have hcongr : ∀ (m : Nat) (s : Int),
      sumRange (fun t => d1 (d1 f) t * d1 (d1 f) t) s m =
        sumRange (fun t => d2 f t * d2 f t) s m := by
    intro m
    induction m with
    | zero => intro s; simp [sumRange]
    | succ m ih =>
      intro s
      simp only [sumRange]
      have : d1 (d1 f) s = d2 f s := (d2_eq_d1 f s).symm
      rw [this, ih]
  rw [hcongr]

/-! ### Support of a ramp field -/

theorem ramp_zero_left (H d : Int) (hd : d < 0) : ramp H d = 0 := by
  simp [ramp]
  omega

theorem ramp_zero_right (H d : Int) (_hH : 1 ≤ H) (hd : H ≤ d) : ramp H d = 0 := by
  simp [ramp]
  omega

theorem field_zero_left (H t : Int) (marks : List Int)
    (h : ∀ a ∈ marks, t < a) : field H marks t = 0 := by
  induction marks with
  | nil => rfl
  | cons a as ih =>
    have hta : t < a := h a (by simp)
    have hr : ramp H (t - a) = 0 := ramp_zero_left H (t - a) (by omega)
    simp only [field, hr, Int.zero_add]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

theorem field_zero_right (H t : Int) (marks : List Int) (hH : 1 ≤ H)
    (h : ∀ a ∈ marks, a + H ≤ t) : field H marks t = 0 := by
  induction marks with
  | nil => rfl
  | cons a as ih =>
    have hta : a + H ≤ t := h a (by simp)
    have hr : ramp H (t - a) = 0 := ramp_zero_right H (t - a) hH (by omega)
    simp only [field, hr, Int.zero_add]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb))

def minMark : List Int → Int
  | [] => 0
  | a :: as => as.foldl min a

def maxMark : List Int → Int
  | [] => 0
  | a :: as => as.foldl max a

theorem foldl_min_le_acc (xs : List Int) (acc : Int) :
    xs.foldl min acc ≤ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact Int.le_trans (ih (min acc c)) (Int.min_le_left _ _)

theorem foldl_min_le_mem (xs : List Int) (acc x : Int) (hx : x ∈ xs) :
    xs.foldl min acc ≤ x := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Int.le_trans (foldl_min_le_acc cs (min acc x)) (Int.min_le_right _ _)
    · exact ih (min acc c) hx

theorem foldl_max_acc_le (xs : List Int) (acc : Int) :
    acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact Int.le_trans (Int.le_max_left _ _) (ih (max acc c))

theorem foldl_max_mem_le (xs : List Int) (acc x : Int) (hx : x ∈ xs) :
    x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Int.le_trans (Int.le_max_right _ _) (foldl_max_acc_le cs (max acc x))
    · exact ih (max acc c) hx

theorem minMark_le_of_mem (marks : List Int) (a : Int) (ha : a ∈ marks) :
    minMark marks ≤ a := by
  cases marks with
  | nil => simp at ha
  | cons b bs =>
    simp only [minMark]
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact foldl_min_le_acc bs a
    · exact foldl_min_le_mem bs b a ha

theorem le_maxMark_of_mem (marks : List Int) (a : Int) (ha : a ∈ marks) :
    a ≤ maxMark marks := by
  cases marks with
  | nil => simp at ha
  | cons b bs =>
    simp only [maxMark]
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact foldl_max_acc_le bs a
    · exact foldl_max_mem_le bs b a ha

/-- Canonical padded window origin: two steps left of the leftmost mark. -/
def windowOrigin (marks : List Int) : Int := minMark marks - 2

/-- Canonical padded window length, covering every ramp sample plus two
right pads.  For empty marks the length is 0. -/
def windowLen (H : Int) (marks : List Int) : Nat :=
  match marks with
  | [] => 0
  | _ :: _ =>
    (maxMark marks + H + 2 - windowOrigin marks).toNat

theorem windowLen_pos (H : Int) (a : Int) (as : List Int) (hH : 1 ≤ H) :
    1 ≤ windowLen H (a :: as) := by
  simp only [windowLen, windowOrigin]
  have hmax : a ≤ maxMark (a :: as) := le_maxMark_of_mem _ a (by simp)
  have hmin : minMark (a :: as) ≤ a := minMark_le_of_mem _ a (by simp)
  have hpos : 0 < maxMark (a :: as) + H + 2 - (minMark (a :: as) - 2) := by
    omega
  have : 1 ≤ (maxMark (a :: as) + H + 2 - (minMark (a :: as) - 2)).toNat := by
    omega
  exact this

theorem mem_window (H : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) (a : Int) (ha : a ∈ marks) :
    windowOrigin marks ≤ a ∧
      a < windowOrigin marks + (windowLen H marks : Int) := by
  have hmin := minMark_le_of_mem marks a ha
  have hmax := le_maxMark_of_mem marks a ha
  constructor
  · simp only [windowOrigin]; omega
  · cases marks with
    | nil => simp at hne
    | cons b bs =>
      simp only [windowLen, windowOrigin]
      have hnn : 0 ≤ maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) := by
        have hbmin := minMark_le_of_mem (b :: bs) b (by simp)
        have hbmax := le_maxMark_of_mem (b :: bs) b (by simp)
        omega
      have hto : ((maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2)).toNat : Int) =
          maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) :=
        Int.toNat_of_nonneg hnn
      omega

theorem field_pad_left1 (H : Int) (marks : List Int) (_hH : 1 ≤ H)
    (_hne : marks ≠ []) :
    field H marks (windowOrigin marks - 1) = 0 := by
  apply field_zero_left
  intro a ha
  have := minMark_le_of_mem marks a ha
  simp only [windowOrigin]
  omega

theorem field_pad_left2 (H : Int) (marks : List Int) (_hH : 1 ≤ H)
    (_hne : marks ≠ []) :
    field H marks (windowOrigin marks - 2) = 0 := by
  apply field_zero_left
  intro a ha
  have := minMark_le_of_mem marks a ha
  simp only [windowOrigin]
  omega

theorem field_pad_right1 (H : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    field H marks (windowOrigin marks + (windowLen H marks : Int)) = 0 := by
  apply field_zero_right H _ marks hH
  intro a ha
  have hmax := le_maxMark_of_mem marks a ha
  cases marks with
  | nil => simp at hne
  | cons b bs =>
    simp only [windowLen, windowOrigin]
    have hnn : 0 ≤ maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) := by
      have hbmin := minMark_le_of_mem (b :: bs) b (by simp)
      have hbmax := le_maxMark_of_mem (b :: bs) b (by simp)
      omega
    have hto : ((maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2)).toNat : Int) =
        maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) :=
      Int.toNat_of_nonneg hnn
    omega

theorem field_pad_right2 (H : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    field H marks (windowOrigin marks + (windowLen H marks : Int) + 1) = 0 := by
  apply field_zero_right H _ marks hH
  intro a ha
  have hmax := le_maxMark_of_mem marks a ha
  cases marks with
  | nil => simp at hne
  | cons b bs =>
    simp only [windowLen, windowOrigin]
    have hnn : 0 ≤ maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) := by
      have hbmin := minMark_le_of_mem (b :: bs) b (by simp)
      have hbmax := le_maxMark_of_mem (b :: bs) b (by simp)
      omega
    have hto : ((maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2)).toNat : Int) =
        maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) :=
      Int.toNat_of_nonneg hnn
    omega

def fieldWindow (H : Int) (marks : List Int) : List Int :=
  evalWindow (field H marks) (windowOrigin marks) (windowLen H marks)

theorem field_delta2_window (H : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    l2 (diffs (diffs (fieldWindow H marks))) =
      sumRange (fun t => d2 (field H marks) t * d2 (field H marks) t)
        (windowOrigin marks) (windowLen H marks + 2) := by
  simp only [fieldWindow]
  exact delta2_energy_window (field H marks) (windowOrigin marks)
    (windowLen H marks)
    (field_pad_left1 H marks hH hne)
    (field_pad_left2 H marks hH hne)
    (field_pad_right1 H marks hH hne)
    (field_pad_right2 H marks hH hne)

theorem field_l2_window (H : Int) (marks : List Int) :
    l2 (fieldWindow H marks) =
      sumRange (fun t => field H marks t * field H marks t)
        (windowOrigin marks) (windowLen H marks) := by
  simp only [fieldWindow, l2_evalWindow]

theorem field_poincare (H : Int) (marks : List Int) :
    l2 (diffs (diffs (fieldWindow H marks))) ≤ 16 * l2 (fieldWindow H marks) :=
  delta2_energy_le _

/-! ### Residue deviation fields -/

def residuePred (q r : Int) (a : Int) : Bool := decide (a % q = r)

def residueMarks (marks : List Int) (q r : Int) : List Int :=
  marks.filter (residuePred q r)

def residueField (H q r : Int) (marks : List Int) (t : Int) : Int :=
  field H (residueMarks marks q r) t

/-- Integer `q`-scaled deviation `q F_r - F`. -/
def devField (H q r : Int) (marks : List Int) (t : Int) : Int :=
  q * residueField H q r marks t - field H marks t

theorem residuePred_iff (q r a : Int) :
    residuePred q r a = true ↔ a % q = r := by
  simp [residuePred]

theorem mem_residueMarks (marks : List Int) (q r a : Int) :
    a ∈ residueMarks marks q r ↔ a ∈ marks ∧ a % q = r := by
  simp [residueMarks, List.mem_filter, residuePred]

theorem residueMarks_residue (marks : List Int) (q r : Int) :
    ∀ a ∈ residueMarks marks q r, a % q = r := by
  intro a ha
  exact (mem_residueMarks marks q r a).1 ha |>.2

theorem residueMarks_nodup (marks : List Int) (q r : Int)
    (hnd : marks.Nodup) : (residueMarks marks q r).Nodup :=
  hnd.filter _

theorem residueMarks_sub (marks : List Int) (q r a : Int)
    (ha : a ∈ residueMarks marks q r) : a ∈ marks :=
  ((mem_residueMarks marks q r a).1 ha).1

theorem count_residue_eq (marks : List Int) (q r t : Int) (ht : t % q = r) :
    count (residueMarks marks q r) t = count marks t := by
  induction marks with
  | nil => rfl
  | cons a as ih =>
    by_cases hp : residuePred q r a = true
    · have hkeep : residueMarks (a :: as) q r = a :: residueMarks as q r := by
        simp [residueMarks, hp]
      rw [hkeep]
      simp only [count, impulse]
      by_cases he : t = a
      · subst t
        simp [ih]
      · simp [he, ih]
    · have hdrop : residueMarks (a :: as) q r = residueMarks as q r := by
        simp [residueMarks, hp]
      rw [hdrop, ih]
      have ha : a % q ≠ r := by
        intro h
        exact hp ((residuePred_iff q r a).2 h)
      have hne : t ≠ a := by
        intro h
        subst t
        exact ha ht
      simp [count, impulse, hne]

theorem count_residue_zero (marks : List Int) (q r t : Int) (ht : t % q ≠ r) :
    count (residueMarks marks q r) t = 0 :=
  count_zero_residue (residueMarks marks q r) q r t
    (residueMarks_residue marks q r) ht

theorem count_le_one_of_nodup (marks : List Int) (hnd : marks.Nodup)
    (t : Int) : count marks t ≤ 1 := by
  induction marks with
  | nil => simp [count]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [count, impulse]
    by_cases he : t = a
    · subst t
      have : count as a = 0 := by
        -- a not in tail
        have hnotin : a ∉ as := hnd.1
        exact count_eq_zero_of_not_mem as a hnotin
      simp [this]
    · simp [he]
      exact ih hnd.2

theorem count_nonneg' (marks : List Int) (t : Int) : 0 ≤ count marks t :=
  count_nonneg marks t

/-! ### Start-time curvature of the scaled deviation -/

theorem d2_field (H : Int) (marks : List Int) (t : Int) (hH : 1 ≤ H) :
    d2 (field H marks) t =
      H * count marks t - (H + 1) * count marks (t - 1) +
        count marks (t - H - 1) := by
  simpa [d2] using field_second H marks t hH

theorem d2_eq_curv (H : Int) (marks : List Int) (t : Int) :
    d2 (field H marks) t = curv H marks t := by
  simp [d2, curv]

theorem d2_residue_start (H q r t : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (ht : t % q = r) :
    d2 (residueField H q r marks) t =
      H * count (residueMarks marks q r) t := by
  have h := start_curvature H q r t (residueMarks marks q r) hH hq hmod
    (residueMarks_residue marks q r) ht
  have hd : d2 (residueField H q r marks) t =
      curv H (residueMarks marks q r) t := by
    simp [d2, curv, residueField]
  rwa [hd]

/-- At an own-residue start time of a nodup mark set, the `q`-scaled
deviation curvature is at least `H(q-1) - 1`. -/
theorem start_dev_curvature_ge (H q r a : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hnd : marks.Nodup) (ha : a ∈ marks) (hr : a % q = r) :
    H * (q - 1) - 1 ≤ d2 (devField H q r marks) a := by
  have hH1 : 1 ≤ H := hH
  have hres := d2_residue_start H q r a marks hH hq hmod hr
  have hcntR : count (residueMarks marks q r) a = 1 := by
    have haR : a ∈ residueMarks marks q r :=
      (mem_residueMarks marks q r a).2 ⟨ha, hr⟩
    exact count_self_of_nodup _ (residueMarks_nodup marks q r hnd) a haR
  have hcnt : count marks a = 1 := count_self_of_nodup marks hnd a ha
  have hc1 := count_le_one_of_nodup marks hnd (a - 1)
  have hc1n := count_nonneg' marks (a - 1)
  have hc2 := count_le_one_of_nodup marks hnd (a - H - 1)
  have hc2n := count_nonneg' marks (a - H - 1)
  have hsc := d2_field H marks a hH1
  have hdev : d2 (devField H q r marks) a =
      q * d2 (residueField H q r marks) a - d2 (field H marks) a := by
    simp only [d2, devField]
    grind
  rw [hdev, hres, hcntR, hsc, hcnt]
  -- q H - (H - (H+1) c1 + c2) = H(q-1) + (H+1)c1 - c2 ≥ H(q-1) - 1
  have hc1c : count marks (a - 1) = 0 ∨ count marks (a - 1) = 1 := by omega
  have hc2c : count marks (a - H - 1) = 0 ∨ count marks (a - H - 1) = 1 := by
    omega
  rcases hc1c with h1 | h1 <;> rcases hc2c with h2 | h2 <;>
    simp [h1, h2] <;> grind

theorem start_dev_curvature_abs_ge (H q r a : Int) (marks : List Int)
    (hH : 2 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hnd : marks.Nodup) (ha : a ∈ marks) (hr : a % q = r) :
    (H * (q - 1) - 1) * (H * (q - 1) - 1) ≤
      d2 (devField H q r marks) a * d2 (devField H q r marks) a := by
  have hge := start_dev_curvature_ge H q r a marks (by omega) hq hmod hnd ha hr
  have hpos : 1 ≤ H * (q - 1) - 1 := by
    have : 2 * 1 ≤ H * (q - 1) := Int.mul_le_mul hH (by omega) (by decide) (by omega)
    omega
  have hnn : 0 ≤ d2 (devField H q r marks) a := by omega
  exact Int.mul_le_mul hge hge (by omega) hnn

/-! ### Nodup subsum: marked times sit inside the padded window -/

theorem sumRange_eq_zero_of_zero (g : Int → Int) (t0 : Int) (n : Nat)
    (h : ∀ k < n, g (t0 + (k : Int)) = 0) : sumRange g t0 n = 0 := by
  induction n generalizing t0 with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h0 : g t0 = 0 := by
      simpa using h 0 (Nat.succ_pos _)
    have ht : ∀ k < n, g (t0 + 1 + (k : Int)) = 0 := by
      intro k hk
      have := h (k + 1) (Nat.succ_lt_succ hk)
      have htime : t0 + ((k + 1 : Nat) : Int) = t0 + 1 + (k : Int) := by omega
      rwa [htime] at this
    rw [h0, ih (t0 + 1) ht]
    simp

theorem sumRange_nonneg_sub (g : Int → Int) (hg : ∀ t, 0 ≤ g t)
    (t0 a : Int) (n : Nat)
    (ha : t0 ≤ a ∧ a < t0 + (n : Int)) :
    g a ≤ sumRange g t0 n := by
  induction n generalizing t0 with
  | zero =>
    simp at ha
    omega
  | succ n ih =>
    simp only [sumRange]
    by_cases he : a = t0
    · subst a
      have := sumRange_nonneg g hg (t0 + 1) n
      omega
    · have ha' : t0 + 1 ≤ a ∧ a < t0 + 1 + (n : Int) := by
        constructor <;> omega
      have := ih (t0 + 1) ha'
      have := hg t0
      omega

theorem sumRange_congr (g g' : Int → Int) (t0 : Int) (n : Nat)
    (h : ∀ k < n, g (t0 + (k : Int)) = g' (t0 + (k : Int))) :
    sumRange g t0 n = sumRange g' t0 n := by
  induction n generalizing t0 with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange]
    have h0 : g t0 = g' t0 := by simpa using h 0 (Nat.succ_pos _)
    have ht : ∀ k < n, g (t0 + 1 + (k : Int)) = g' (t0 + 1 + (k : Int)) := by
      intro k hk
      have := h (k + 1) (Nat.succ_lt_succ hk)
      have htime : t0 + ((k + 1 : Nat) : Int) = t0 + 1 + (k : Int) := by omega
      rwa [htime] at this
    rw [h0, ih (t0 + 1) ht]

theorem sumRange_extract (g : Int → Int) (t0 a : Int) (n : Nat)
    (ha : t0 ≤ a ∧ a < t0 + (n : Int)) :
    sumRange g t0 n =
      g a + sumRange (fun t => if t = a then 0 else g t) t0 n := by
  induction n generalizing t0 with
  | zero =>
    simp at ha
    omega
  | succ n ih =>
    simp only [sumRange]
    by_cases he : t0 = a
    · subst t0
      have htail :
          sumRange g (a + 1) n =
            sumRange (fun t => if t = a then 0 else g t) (a + 1) n := by
        apply sumRange_congr
        intro k hk
        have : a + 1 + (k : Int) ≠ a := by omega
        simp [this]
      have h0 : (if a = a then (0 : Int) else g a) = 0 := by simp
      rw [htail, h0]
      omega
    · have ha2 : t0 + 1 ≤ a ∧ a < t0 + 1 + (n : Int) := by
        constructor <;> omega
      have := ih (t0 + 1) ha2
      have hne : t0 ≠ a := he
      simp [hne]
      omega

theorem nodup_sum_le_sumRange (marks : List Int) (g : Int → Int)
    (hnd : marks.Nodup) (hg : ∀ t, 0 ≤ g t)
    (t0 : Int) (n : Nat)
    (hin : ∀ a ∈ marks, t0 ≤ a ∧ a < t0 + (n : Int)) :
    (marks.map g).sum ≤ sumRange g t0 n := by
  induction marks generalizing g with
  | nil =>
    simp
    exact sumRange_nonneg g hg t0 n
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have ha := hin a (by simp)
    let g' : Int → Int := fun t => if t = a then 0 else g t
    have hg' : ∀ t, 0 ≤ g' t := by
      intro t
      simp only [g']
      split <;> simp [hg]
    have hsplit := sumRange_extract g t0 a n ha
    have hmap : as.map g = as.map g' := by
      apply List.map_congr_left
      intro b hb
      have hne : b ≠ a := by
        intro h
        exact hnd.1 (h ▸ hb)
      simp [g', hne]
    have htail : ∀ b ∈ as, t0 ≤ b ∧ b < t0 + (n : Int) :=
      fun b hb => hin b (List.mem_cons_of_mem a hb)
    have htail_le : (as.map g).sum ≤ sumRange g' t0 n := by
      rw [hmap]
      exact ih g' hnd.2 hg' htail
    have hsplit' : sumRange g t0 n = g a + sumRange g' t0 n := hsplit
    simp only [List.map_cons, List.sum_cons]
    have hga := hg a
    omega

/-! ### Transfer: curvature deviation lower-bounds deviation energy -/

def devWindow (H q r : Int) (marks : List Int) : List Int :=
  evalWindow (devField H q r marks) (windowOrigin marks) (windowLen H marks)

theorem residueField_zero_left (H q r t : Int) (marks : List Int)
    (h : ∀ a ∈ marks, t < a) :
    residueField H q r marks t = 0 :=
  field_zero_left H t (residueMarks marks q r)
    (fun a ha => h a (residueMarks_sub marks q r a ha))

theorem residueField_zero_right (H q r t : Int) (marks : List Int)
    (hH : 1 ≤ H) (h : ∀ a ∈ marks, a + H ≤ t) :
    residueField H q r marks t = 0 :=
  field_zero_right H t (residueMarks marks q r) hH
    (fun a ha => h a (residueMarks_sub marks q r a ha))

theorem devField_pad_left1 (H q r : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    devField H q r marks (windowOrigin marks - 1) = 0 := by
  have hf := field_pad_left1 H marks hH hne
  have hr : residueField H q r marks (windowOrigin marks - 1) = 0 := by
    apply residueField_zero_left
    intro a ha
    have := minMark_le_of_mem marks a ha
    simp only [windowOrigin]
    omega
  simp [devField, hf, hr]

theorem devField_pad_left2 (H q r : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    devField H q r marks (windowOrigin marks - 2) = 0 := by
  have hf := field_pad_left2 H marks hH hne
  have hr : residueField H q r marks (windowOrigin marks - 2) = 0 := by
    apply residueField_zero_left
    intro a ha
    have := minMark_le_of_mem marks a ha
    simp only [windowOrigin]
    omega
  simp [devField, hf, hr]

theorem devField_pad_right1 (H q r : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    devField H q r marks
      (windowOrigin marks + (windowLen H marks : Int)) = 0 := by
  have hf := field_pad_right1 H marks hH hne
  have hr : residueField H q r marks
      (windowOrigin marks + (windowLen H marks : Int)) = 0 := by
    apply residueField_zero_right H q r _ marks hH
    intro a ha
    have hmax := le_maxMark_of_mem marks a ha
    cases marks with
    | nil => simp at hne
    | cons b bs =>
      simp only [windowLen, windowOrigin]
      have hnn : 0 ≤ maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) := by
        have hbmin := minMark_le_of_mem (b :: bs) b (by simp)
        have hbmax := le_maxMark_of_mem (b :: bs) b (by simp)
        omega
      have hto : ((maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2)).toNat : Int) =
          maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) :=
        Int.toNat_of_nonneg hnn
      omega
  simp [devField, hf, hr]

theorem devField_pad_right2 (H q r : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    devField H q r marks
      (windowOrigin marks + (windowLen H marks : Int) + 1) = 0 := by
  have hf := field_pad_right2 H marks hH hne
  have hr : residueField H q r marks
      (windowOrigin marks + (windowLen H marks : Int) + 1) = 0 := by
    apply residueField_zero_right H q r _ marks hH
    intro a ha
    have hmax := le_maxMark_of_mem marks a ha
    cases marks with
    | nil => simp at hne
    | cons b bs =>
      simp only [windowLen, windowOrigin]
      have hnn : 0 ≤ maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) := by
        have hbmin := minMark_le_of_mem (b :: bs) b (by simp)
        have hbmax := le_maxMark_of_mem (b :: bs) b (by simp)
        omega
      have hto : ((maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2)).toNat : Int) =
          maxMark (b :: bs) + H + 2 - (minMark (b :: bs) - 2) :=
        Int.toNat_of_nonneg hnn
      omega
  simp [devField, hf, hr]

theorem dev_delta2_window (H q r : Int) (marks : List Int) (hH : 1 ≤ H)
    (hne : marks ≠ []) :
    l2 (diffs (diffs (devWindow H q r marks))) =
      sumRange (fun t => d2 (devField H q r marks) t *
        d2 (devField H q r marks) t)
        (windowOrigin marks) (windowLen H marks + 2) := by
  simp only [devWindow]
  exact delta2_energy_window (devField H q r marks) (windowOrigin marks)
    (windowLen H marks)
    (devField_pad_left1 H q r marks hH hne)
    (devField_pad_left2 H q r marks hH hne)
    (devField_pad_right1 H q r marks hH hne)
    (devField_pad_right2 H q r marks hH hne)

theorem dev_poincare (H q r : Int) (marks : List Int) :
    l2 (diffs (diffs (devWindow H q r marks))) ≤
      16 * l2 (devWindow H q r marks) :=
  delta2_energy_le _

/-- Start-time deviation curvature energy of one residue, summed on its marks. -/
def startDevEnergy (H q r : Int) (marks : List Int) : Int :=
  ((residueMarks marks q r).map fun a =>
      d2 (devField H q r marks) a * d2 (devField H q r marks) a).sum

theorem startDevEnergy_le_window (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hnd : marks.Nodup) (hne : marks ≠ []) :
    startDevEnergy H q r marks ≤
      l2 (diffs (diffs (devWindow H q r marks))) := by
  rw [dev_delta2_window H q r marks hH hne]
  have hndR := residueMarks_nodup marks q r hnd
  have hg : ∀ t, 0 ≤ d2 (devField H q r marks) t *
      d2 (devField H q r marks) t := fun t => sq_nonneg _
  have hin : ∀ a ∈ residueMarks marks q r,
      windowOrigin marks ≤ a ∧
        a < windowOrigin marks + ((windowLen H marks + 2 : Nat) : Int) := by
    intro a ha
    have := mem_window H marks hH hne a (residueMarks_sub marks q r a ha)
    constructor
    · exact this.1
    · have : (windowLen H marks : Int) ≤
          ((windowLen H marks + 2 : Nat) : Int) := by omega
      omega
  simpa [startDevEnergy] using
    nodup_sum_le_sumRange (residueMarks marks q r)
      (fun t => d2 (devField H q r marks) t * d2 (devField H q r marks) t)
      hndR hg (windowOrigin marks) (windowLen H marks + 2) hin

/-- **Poincare transfer, one residue.**  The `q`-scaled deviation energy
of residue `r` is at least `1/16` of its start-time deviation curvature
energy. -/
theorem poincare_transfer_residue (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hnd : marks.Nodup) (hne : marks ≠ []) :
    startDevEnergy H q r marks ≤ 16 * l2 (devWindow H q r marks) := by
  have h1 := startDevEnergy_le_window H q r marks hH hnd hne
  have h2 := dev_poincare H q r marks
  omega

theorem list_sum_ge_const (ts : List Int) (f : Int → Int) (c : Int)
    (hf : ∀ t ∈ ts, c ≤ f t) :
    c * (ts.length : Int) ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ht := hf t (by simp)
    have hrest := ih (fun s hs => hf s (List.mem_cons_of_mem t hs))
    have hlen : ((ts.length + 1 : Nat) : Int) = (ts.length : Int) + 1 := by
      simp
    rw [hlen, Int.mul_add, Int.mul_one]
    omega

theorem H_ge_two_of_mod (H q : Int) (hH : 1 ≤ H) (hq : 2 ≤ q)
    (hmod : H % q = 0) : 2 ≤ H := by
  have hq0 : q ≠ 0 := by omega
  have hnn : 0 ≤ H := by omega
  have : H = q * (H / q) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
  -- H is a positive multiple of q ≥ 2, hence H ≥ 2.
  have hdiv : 1 ≤ H / q := by
    have hpos : 0 < H := by omega
    have hqnn : 0 ≤ q := by omega
    have := Int.ediv_pos_of_pos_of_dvd hpos hqnn (Int.dvd_of_emod_eq_zero hmod)
    omega
  have hmul : q * (H / q) = H :=
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
  have hqH : q ≤ H := by
    have := Int.mul_le_mul_of_nonneg_left hdiv (by omega : 0 ≤ q)
    omega
  omega

theorem startDevEnergy_ge (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hnd : marks.Nodup) :
    (H * (q - 1) - 1) * (H * (q - 1) - 1) *
        ((residueMarks marks q r).length : Int) ≤
      startDevEnergy H q r marks := by
  have hH2 := H_ge_two_of_mod H q hH hq hmod
  refine list_sum_ge_const (residueMarks marks q r)
    (fun a => d2 (devField H q r marks) a * d2 (devField H q r marks) a)
    ((H * (q - 1) - 1) * (H * (q - 1) - 1)) ?_
  intro a ha
  have haM := residueMarks_sub marks q r a ha
  have hr := residueMarks_residue marks q r a ha
  exact start_dev_curvature_abs_ge H q r a marks hH2 hq hmod hnd haM hr

/-- Combined transfer: start-time deviation curvature of residue `r`
forces a matching `L²` lower bound on the `q`-scaled deviation window. -/
theorem deviation_energy_ge_start (H q r : Int) (marks : List Int)
    (hH : 1 ≤ H) (hq : 2 ≤ q) (hmod : H % q = 0)
    (hnd : marks.Nodup) (hne : marks ≠ []) :
    (H * (q - 1) - 1) * (H * (q - 1) - 1) *
        ((residueMarks marks q r).length : Int) ≤
      16 * l2 (devWindow H q r marks) := by
  have h1 := startDevEnergy_ge H q r marks hH hq hmod hnd
  have h2 := poincare_transfer_residue H q r marks hH hnd hne
  omega

/-! ### One-mark scaling: deviation energy is cubic, Poincare sees only `H²` -/

theorem field_single (H t : Int) : field H [0] t = ramp H t := by
  simp [field]

/-- Concrete one-mark profile at `H = 12`, `q = 3`.  The `q`-scaled
deviation energy is cubic in the ramp, while the start-curvature
Poincare lower bound is only quadratic. -/
theorem one_mark_deviation_H12 :
    l2 (devWindow 12 3 0 [0]) = 4 * 650 ∧
      l2 (devWindow 12 3 1 [0]) = 650 ∧
      l2 (devWindow 12 3 2 [0]) = 650 ∧
      startDevEnergy 12 3 0 [0] = (12 * 2) * (12 * 2) ∧
      12 * startDevEnergy 12 3 0 [0] < 16 * l2 (devWindow 12 3 0 [0]) := by
  decide

#print axioms diffs_energy_le
#print axioms delta2_energy_le
#print axioms poincare_lower
#print axioms nyquist13_energy
#print axioms nyquist13_curvature
#print axioms sixteen_sharp
#print axioms impulse_curvature
#print axioms rampEnergy_closed
#print axioms rampCurvEnergy_eq
#print axioms ramp_poincare_lossy
#print axioms ramp_poincare_lossy_H12
#print axioms field_poincare
#print axioms start_dev_curvature_ge
#print axioms startDevEnergy_ge
#print axioms poincare_transfer_residue
#print axioms deviation_energy_ge_start
#print axioms one_mark_deviation_H12
#print axioms H_ge_two_of_mod

end PoincareTransfer
