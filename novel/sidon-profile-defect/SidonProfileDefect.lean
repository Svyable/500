/-!
# Sidon profile-conditioned defect — exact wall + lag-filled reject

Erdős #30 lane, Dec 15 (above-Atlas slate lane 5).  Fresh definitions
only; nothing imported from the vacuous `IsSidonDiff` lineage.  Plain
Lean core (no Mathlib), builds standalone:
`lean -DwarningAsError=true SidonProfileDefect.lean`.

## What is proved

Window counts `r_x = |A ∩ [x, x+L]|` over extended windows, a fixed
profile template `φ` (e.g. the forced ramp
`φ_x = m·|[x,x+L]∩[0,N]|/(N+1)`, here abstracted as any integer list),
profile fluctuation `q = Σ (r_x - φ_x)^2`, and slack `S` from the
pair-capacity equation `Σ r_x^2 + 2S = L(L+1) + Σ r_x`
(distinct differences `d ≤ L`, weights `L+1-d`).

1. `profile_conditioned_identity`: the profile-conditioned defect
   `q + 2S` is *exactly*
   `L(L+1) + Σ r - 2⟨r, φ⟩ + ‖φ‖^2`.
   Conditioning on a fixed template moves the obligation to the
   inner product `⟨r, φ⟩` (a linear, weighted-mass statistic of `A`);
   it does not discharge it.  This holds for *every* fixed `φ`, so
   the whole fixed-kernel quadratic class has the same wall: a
   uniform defect bound `q + 2S ≥ η` is equivalent
   (`defect_ge_iff_inner_le`) to a shape bound on `⟨r, φ⟩`, and any
   `γ` improvement must import that shape bound from genuinely
   Sidon input beyond weighted capacity.  Computation
   (`profile_defect.py`, README) shows random and arithmetic sets of
   the same size satisfy the same defect minima and the same
   two-kernel compensation as Singer/Bose–Chowla placements — the
   statistic does not separate Sidon from non-Sidon, so as a
   mechanism for a uniform `ε` below `2√2/3` it is killed.
2. Boundary controls: `φ = r` collapses the defect to `2S`
   (full-profile conditioning is slack alone, which rotations make
   small); `φ = 0` collapses it to the capacity tautology.
3. Lag-filled reject (Joint-2 discipline): signed slack
   `Σ_d w_d (1 - n_d)` over lags with weights `w_d = L+1-d` and
   multiplicities `n_d`.  If every lag is filled (`n_d ≥ 1`) and one
   lag collides (`n_d ≥ 2`, weight `w > 0`), signed slack `≤ -w < 0`:
   a lag-filled non-Sidon control is rejected, quantitatively.
   Conversely `n_d ≤ 1` for all `d` (the Sidon side) gives signed
   slack `≥ 0`, and `n_d = 1` for all `d` gives exactly `0`
   (boundary: `{0,1,3}` at `L = 3`).  Signed slack `≥ 0` is
   necessary, not sufficient — random sets pass it (README).
-/

/-- Fresh Sidon definition, sum form. -/
def IsSidon (A : Nat → Prop) : Prop :=
  ∀ a b c d : Nat, A a → A b → A c → A d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Positive differences of a Sidon set are distinct.  This is the
load-bearing consequence the vacuous difference definition missed. -/
theorem sidon_diff_inj {A : Nat → Prop} (hA : IsSidon A)
    {a b c d : Nat} (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hab : b < a) (hcd : d < c) (h : a - b = c - d) :
    a = c ∧ b = d := by
  have hsum : a + d = c + b := by omega
  rcases hA a d c b ha hd hc hb hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · omega

/-- Falsifier control: `{0,1,2,3}` is not Sidon (`0+3 = 1+2`). -/
theorem not_sidon_0123 : ¬ IsSidon (fun n => n ≤ 3) := by
  intro h
  rcases h 0 3 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

/-- First moment of window counts. -/
def sum1 : List Nat → Nat
  | [] => 0
  | r :: rs => r + sum1 rs

/-- Second moment of window counts. -/
def sum2 : List Nat → Nat
  | [] => 0
  | r :: rs => r * r + sum2 rs

/-- Inner product of window counts with a fixed profile template. -/
def inner : List Nat → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | r :: rs, p :: ps => (r : Int) * p + inner rs ps

/-- Squared norm of the template. -/
def sumSqI : List Int → Int
  | [] => 0
  | p :: ps => p * p + sumSqI ps

/-- Profile fluctuation `q = Σ (r_x - φ_x)^2` (unnormalized). -/
def sumSqDiff : List Nat → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | r :: rs, p :: ps => ((r : Int) - p) ^ 2 + sumSqDiff rs ps

/-- Exact expansion of the profile fluctuation. -/
theorem sumSqDiff_eq (rs : List Nat) (ps : List Int)
    (hlen : rs.length = ps.length) :
    sumSqDiff rs ps = (sum2 rs : Int) - 2 * inner rs ps + sumSqI ps := by
  induction rs generalizing ps with
  | nil =>
    cases ps with
    | nil => simp [sumSqDiff, sum2, inner, sumSqI]
    | cons p ps => simp at hlen
  | cons r rs ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      have hlen' : rs.length = ps.length := by
        simpa using hlen
      simp only [sumSqDiff, sum2, inner, sumSqI]
      rw [ih ps hlen']
      grind

/-- **Profile-conditioned defect identity (exact wall).**
Given the pair-capacity equation with slack `S`,
`Σ r^2 + 2S = L(L+1) + Σ r`, the conditioned defect `q + 2S` equals
`L(L+1) + Σ r - 2⟨r, φ⟩ + ‖φ‖^2` for *every* fixed template `φ` of
matching length.  No choice of fixed kernel escapes the inner
product: that linear shape statistic is the whole obligation. -/
theorem profile_conditioned_identity (rs : List Nat) (ps : List Int)
    (L S : Nat) (hlen : rs.length = ps.length)
    (hcap : sum2 rs + 2 * S = L * (L + 1) + sum1 rs) :
    sumSqDiff rs ps + 2 * (S : Int)
      = (L * (L + 1) : Int) + sum1 rs - 2 * inner rs ps + sumSqI ps := by
  rw [sumSqDiff_eq rs ps hlen]
  have h : (sum2 rs : Int) + 2 * S = L * (L + 1) + sum1 rs := by
    exact_mod_cast hcap
  omega

/-- Corollary: a uniform conditioned-defect bound `q + 2S ≥ η` is
*equivalent* to the shape bound `2⟨r, φ⟩ ≤ L(L+1) + Σr + ‖φ‖^2 - η`.
Proving the defect bound and proving the shape bound are the same
task; profile conditioning alone buys nothing. -/
theorem defect_ge_iff_inner_le (rs : List Nat) (ps : List Int)
    (L S : Nat) (hlen : rs.length = ps.length)
    (hcap : sum2 rs + 2 * S = L * (L + 1) + sum1 rs) (η : Int) :
    η ≤ sumSqDiff rs ps + 2 * (S : Int) ↔
      2 * inner rs ps
        ≤ (L * (L + 1) : Int) + sum1 rs + sumSqI ps - η := by
  rw [profile_conditioned_identity rs ps L S hlen hcap]
  constructor <;> intro h <;> omega

/-- Boundary control 1: conditioning on the full profile (`φ = r`)
collapses the fluctuation to zero; the defect is slack alone. -/
theorem sumSqDiff_self (rs : List Nat) :
    sumSqDiff rs (rs.map (fun r : Nat => (r : Int))) = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, sumSqDiff]
    rw [ih]
    simp

/-- Boundary control 2: the zero template recovers the capacity
tautology `q + 2S = L(L+1) + Σr` (single-kernel wall). -/
theorem defect_zero_template (rs : List Nat) (L S : Nat)
    (hcap : sum2 rs + 2 * S = L * (L + 1) + sum1 rs) :
    sumSqDiff rs (rs.map (fun _ => (0 : Int))) + 2 * (S : Int)
      = (L * (L + 1) : Int) + sum1 rs := by
  have hlen : rs.length = (rs.map (fun _ => (0 : Int))).length := by simp
  have hinner : ∀ rs : List Nat, inner rs (rs.map (fun _ => (0 : Int))) = 0 := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, inner]
      rw [ih]; simp
  have hnorm : ∀ rs : List Nat, sumSqI (rs.map (fun _ => (0 : Int))) = 0 := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, sumSqI]
      rw [ih]; simp
  replace hinner := hinner rs
  replace hnorm := hnorm rs
  rw [profile_conditioned_identity rs _ L S hlen hcap, hinner, hnorm]
  simp

/-! ## Lag-filled reject -/

/-- Signed slack over a list of `(weight, multiplicity)` lag entries:
`Σ w_d (1 - n_d)`.  For window slack the weights are `w_d = L+1-d`. -/
def signedSlack : List (Nat × Nat) → Int
  | [] => 0
  | (w, n) :: t => (w : Int) * (1 - (n : Int)) + signedSlack t

/-- Sidon side: if every lag multiplicity is at most 1, signed slack
is nonnegative. -/
theorem signedSlack_nonneg_of_le_one (l : List (Nat × Nat))
    (h : ∀ e ∈ l, e.2 ≤ 1) : 0 ≤ signedSlack l := by
  induction l with
  | nil => simp [signedSlack]
  | cons e t ih =>
    obtain ⟨w, n⟩ := e
    have hn : n ≤ 1 := h (w, n) (by simp)
    have ht : 0 ≤ signedSlack t :=
      ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [signedSlack]
    have hterm : (0 : Int) ≤ (w : Int) * (1 - (n : Int)) := by
      apply Int.mul_nonneg (by exact_mod_cast Nat.zero_le w)
      have : (n : Int) ≤ 1 := by exact_mod_cast hn
      omega
    omega

/-- Boundary: every lag filled exactly once gives signed slack
exactly zero (`{0,1,3}` at `L = 3` is the smallest instance). -/
theorem signedSlack_eq_zero_of_eq_one (l : List (Nat × Nat))
    (h : ∀ e ∈ l, e.2 = 1) : signedSlack l = 0 := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨w, n⟩ := e
    have hn : n = 1 := h (w, n) (by simp)
    have ht : signedSlack t = 0 :=
      ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [signedSlack]
    rw [ht, hn]
    simp

/-- Filled side: if every lag is filled (`n_d ≥ 1`), signed slack is
nonpositive. -/
theorem signedSlack_nonpos_of_filled (l : List (Nat × Nat))
    (h : ∀ e ∈ l, 1 ≤ e.2) : signedSlack l ≤ 0 := by
  induction l with
  | nil => simp [signedSlack]
  | cons e t ih =>
    obtain ⟨w, n⟩ := e
    have hn : 1 ≤ n := h (w, n) (by simp)
    have ht : signedSlack t ≤ 0 :=
      ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [signedSlack]
    have hterm : (w : Int) * (1 - (n : Int)) ≤ 0 := by
      have hw : (0 : Int) ≤ w := by exact_mod_cast Nat.zero_le w
      have h1n : (1 : Int) - (n : Int) ≤ 0 := by
        have : (1 : Int) ≤ n := by exact_mod_cast hn
        omega
      exact Int.mul_nonpos_of_nonneg_of_nonpos hw h1n
    omega

/-- **Lag-filled reject, quantitative.**  If every lag is filled and
the head lag collides (`n ≥ 2`) with positive weight `w`, signed
slack is at most `-w`, hence strictly negative: the defect measure
rejects a lag-filled non-Sidon control, by at least the collision
lag's weight.  (Order the colliding lag first; the statement is
about the list as given.) -/
theorem lag_filled_reject (w n : Nat) (t : List (Nat × Nat))
    (hw : 0 < w) (hn : 2 ≤ n) (h : ∀ e ∈ t, 1 ≤ e.2) :
    signedSlack ((w, n) :: t) ≤ -(w : Int) ∧
      signedSlack ((w, n) :: t) < 0 := by
  have ht : signedSlack t ≤ 0 := signedSlack_nonpos_of_filled t h
  have hw' : (0 : Int) < w := by exact_mod_cast hw
  have hterm : (w : Int) * (1 - (n : Int)) ≤ -(w : Int) := by
    have hn' : (2 : Int) ≤ n := by exact_mod_cast hn
    have : (w : Int) * (1 - (n : Int)) = (w : Int) - (w : Int) * n := by grind
    rw [this]
    have hmul : (w : Int) * 2 ≤ (w : Int) * n :=
      Int.mul_le_mul_of_nonneg_left hn' (by omega)
    omega
  have hdef : signedSlack ((w, n) :: t)
      = (w : Int) * (1 - (n : Int)) + signedSlack t := rfl
  rw [hdef]
  constructor <;> omega

/-- Small exact controls, checked by `decide`/`rfl`:
`{0,1,3}` at `L=3` (weights 3,2,1; multiplicities 1,1,1) is the
zero boundary; `{0,1,2,3}` (multiplicities 3,2,1) is lag-filled and
rejected with signed slack `-8`; `{0,1,4}` at `L=4` (weights 4,3,2,1;
multiplicities 1,0,0,1) has positive signed slack `5`. -/
theorem control_boundary_013 : signedSlack [(3, 1), (2, 1), (1, 1)] = 0 := by
  decide

theorem control_reject_0123 : signedSlack [(3, 3), (2, 2), (1, 1)] = -8 := by
  decide

theorem control_accept_014 : signedSlack [(4, 1), (3, 0), (2, 0), (1, 1)] = 5 := by
  decide

#print axioms sidon_diff_inj
#print axioms not_sidon_0123
#print axioms sumSqDiff_eq
#print axioms profile_conditioned_identity
#print axioms defect_ge_iff_inner_le
#print axioms sumSqDiff_self
#print axioms defect_zero_template
#print axioms signedSlack_nonneg_of_le_one
#print axioms signedSlack_eq_zero_of_eq_one
#print axioms signedSlack_nonpos_of_filled
#print axioms lag_filled_reject
#print axioms control_boundary_013
#print axioms control_reject_0123
#print axioms control_accept_014
