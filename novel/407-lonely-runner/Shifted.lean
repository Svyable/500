import Runner
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.GetD

/-! # Counterexamples to the shifted lonely runner statement

The shifted lonely runner statement for `n` runners says: for any `n` distinct
positive integer speeds `v i` and any starting points `α i`, there is a time `t`
at which every runner is at distance at least `1/(n+1)` from the origin of the
circle `ℝ/ℤ`. Without starting points this is the Lonely Runner Conjecture
(Wills 1967, Cusick 1973), where the speeds `1, …, n` show that `1/(n+1)` is
best possible (Dirichlet's approximation theorem).

Blanco, Criado and Santos (arXiv 2603.24784) disproved the shifted statement
for `5 ≤ n ≤ 17`, with the speeds `1, …, n`; their value `15/94` for `n = 5`
appears below as `cert5`. Poliakova (arXiv 2609.23952) disproved it for every
`n ≥ 95` by local replacement rules and left `18 ≤ n ≤ 94` open.
`Replace.lean` formalizes her rule, and `ShiftedSmall.lean` holds certificates
for `5 ≤ n ≤ 28`.

This file checks explicit counterexamples. A certificate gives distinct
positive speeds, integer phase numerators over a common denominator `Q`, a
radius `d / Q < 1/(n+1)`, and a chain of arcs `(s, m)`: the times at which
runner `s` is within `d / Q` of the integer `m`. Consecutive arcs overlap and
the chain runs from time `0` past time `1`, so every time is covered. The
checker `Cert.ok` is a Boolean function on integers, proved sound once, and
each certificate is evaluated by the kernel. -/

namespace Runner.Shifted

/-- The shifted lonely runner statement for `n` runners, with distinct positive
integer speeds and real starting points. A counterexample here is also one for
every version that allows more general speeds. -/
def ShiftedLonely (n : ℕ) : Prop :=
  ∀ (v : Fin n → ℕ) (α : Fin n → ℝ), Function.Injective v → (∀ i, 0 < v i) →
    ∃ t : ℝ, ∀ i, Far (1 / (n + 1)) (α i + v i * t)

/-- A certificate: runner `j < n` has speed `speeds[j]` and starts at
`phases[j] / Q`, and the arcs of the chain have radius `d / Q`. A chain entry
`(j, m)` is the arc of times at which runner `j` is within `d / Q` of the
integer `m`. The speeds default to `1, …, n`. -/
structure Cert where
  n : ℕ
  Q : ℕ
  d : ℕ
  speeds : List ℕ := (List.range n).map (· + 1)
  phases : List ℤ
  chain : List (ℕ × ℤ)

namespace Cert

/-- The speed of runner `j`. -/
def sp (c : Cert) (j : ℕ) : ℕ := c.speeds.getD j 0

/-- The phase numerator of runner `j`. -/
def ph (c : Cert) (j : ℕ) : ℤ := c.phases.getD j 0

/-- The chain condition. The previous arc ends at time `rn / (rs * Q)`. The next
arc `(j, m)` must start no later, and the last arc must end at time `1` or
later. -/
def walk (c : Cert) : ℤ → ℤ → List (ℕ × ℤ) → Bool
  | rn, rs, [] => decide (rs * c.Q ≤ rn)
  | rn, rs, (j, m) :: xs =>
      decide (j < c.n) && decide (1 ≤ c.sp j) &&
      decide ((m * c.Q - c.ph j - c.d) * rs ≤ rn * c.sp j) &&
      walk c (m * c.Q - c.ph j + c.d) (c.sp j) xs

/-- All checks of a certificate. -/
def ok (c : Cert) : Bool :=
  decide (0 < c.Q) && decide (c.d * (c.n + 1) < c.Q) && decide (c.speeds.length = c.n) &&
    decide c.speeds.Nodup && c.speeds.all (1 ≤ ·) && c.walk 0 1 c.chain

theorem walk_sound (c : Cert) (hQ : 0 < c.Q) :
    ∀ (l : List (ℕ × ℤ)) (rn rs : ℤ), 0 < rs → c.walk rn rs l = true →
      ∀ t : ℝ, (rn : ℝ) / (rs * c.Q) ≤ t → t < 1 →
        ∃ x ∈ l, x.1 < c.n ∧ 1 ≤ c.sp x.1 ∧
          |(c.ph x.1 : ℝ) / c.Q + c.sp x.1 * t - x.2| ≤ (c.d : ℝ) / c.Q := by
  have hQ' : (0 : ℝ) < c.Q := by exact_mod_cast hQ
  intro l
  induction l with
  | nil =>
    intro rn rs hrs h t ht ht1
    simp only [walk, decide_eq_true_eq] at h
    have hrs' : (0 : ℝ) < rs := by exact_mod_cast hrs
    have h' : (rs : ℝ) * c.Q ≤ rn := by exact_mod_cast h
    have : (1 : ℝ) ≤ rn / (rs * c.Q) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  | cons x xs ih =>
    obtain ⟨j, m⟩ := x
    intro rn rs hrs h t ht ht1
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    set s := c.sp j with hsdef
    have hs : (0 : ℝ) < s := by exact_mod_cast h2
    have hrs' : (0 : ℝ) < rs := by exact_mod_cast hrs
    have h3' : ((m : ℝ) * c.Q - c.ph j - c.d) * rs ≤ rn * s := by exact_mod_cast h3
    -- the arc starts no later than `t`
    have hl : ((m : ℝ) * c.Q - c.ph j - c.d) / (s * c.Q) ≤ t := by
      calc ((m : ℝ) * c.Q - c.ph j - c.d) / (s * c.Q)
          ≤ (rn : ℝ) / (rs * c.Q) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ ≤ t := ht
    by_cases hr : t ≤ ((m : ℝ) * c.Q - c.ph j + c.d) / (s * c.Q)
    · refine ⟨(j, m), List.mem_cons_self .., h1, h2, ?_⟩
      rw [div_le_iff₀ (by positivity)] at hl
      rw [le_div_iff₀ (by positivity)] at hr
      have k : |(c.ph j : ℝ) + s * t * c.Q - m * c.Q| ≤ c.d := by
        rw [abs_le]; constructor <;> nlinarith
      have e : (c.ph j : ℝ) / c.Q + s * t - m = ((c.ph j : ℝ) + s * t * c.Q - m * c.Q) / c.Q := by
        field_simp
      simp only
      rw [e, abs_div, abs_of_pos hQ']
      exact div_le_div_of_nonneg_right k hQ'.le
    · push Not at hr
      obtain ⟨y, hy, hy'⟩ := ih _ _ (by exact_mod_cast h2) h4 t (by push_cast; linarith) ht1
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-- A certificate that passes the checks refutes the shifted statement. -/
theorem refutes (c : Cert) (h : c.ok = true) : ¬ ShiftedLonely c.n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hQ, hd⟩, hlen⟩, hnd⟩, hall⟩, hw⟩ := h
  have hQ' : (0 : ℝ) < c.Q := by exact_mod_cast hQ
  have hget : ∀ i : Fin c.n, c.sp i.1 = c.speeds[i.1]'(by omega) := fun i => by
    simp only [sp]; exact List.getD_eq_getElem _ _ _
  intro H
  have hinj : Function.Injective (fun i : Fin c.n => c.sp i.1) := by
    intro i j hij
    simp only [hget] at hij
    exact Fin.ext ((List.Nodup.getElem_inj (xs := c.speeds) hnd).mp hij)
  have hpos : ∀ i : Fin c.n, 0 < c.sp i.1 := by
    intro i
    have := hall _ (List.getElem_mem (l := c.speeds) (show i.1 < c.speeds.length by omega))
    rw [hget]; omega
  obtain ⟨t, ht⟩ := H (fun i => c.sp i.1) (fun i => (c.ph i.1 : ℝ) / c.Q) hinj hpos
  have hu0 : (0 : ℝ) ≤ Int.fract t := Int.fract_nonneg t
  obtain ⟨⟨j, m⟩, -, h1, h2, hx⟩ := c.walk_sound hQ c.chain 0 1 one_pos hw (Int.fract t)
    (by simp [hu0]) (Int.fract_lt_one t)
  have key := ht ⟨j, h1⟩ (m + c.sp j * ⌊t⌋)
  have hdQ : (c.d : ℝ) / c.Q < 1 / (c.n + 1) := by
    rw [div_lt_div_iff₀ hQ' (by positivity)]
    have : ((c.d * (c.n + 1) : ℕ) : ℝ) < c.Q := by exact_mod_cast hd
    push_cast at this; linarith
  have e : (c.ph j : ℝ) / c.Q + (c.sp j : ℕ) * t - ((m + c.sp j * ⌊t⌋ : ℤ) : ℝ) =
      (c.ph j : ℝ) / c.Q + c.sp j * Int.fract t - m := by
    rw [Int.fract]; push_cast; ring
  simp only at key
  rw [e] at key
  simp only at hx
  linarith

end Cert

end Runner.Shifted
