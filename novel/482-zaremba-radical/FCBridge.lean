/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

/-!
# Zaremba's minimax function

The five basic definitions follow the proposal in google-deepmind/formal-conjectures
PR #3838 at 30bf2ffa95ff14aa150db63902fc1d44bf479515. We prove a criterion via
Euclidean division, including both degenerate denominators and the sharp lower bound.
-/

namespace ZarembaConjecture

/-- The finite list of partial quotients in the simple continued fraction expansion of a
nonnegative rational `a / d` with positive denominator. -/
def partialQuotients : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, d + 1 => a / (d + 1) :: partialQuotients (d + 1) (a % (d + 1))
termination_by _ d => d
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The maximum partial quotient of `a / d`, taking the value `0` when `d = 0`. -/
def maxPartialQuotient (a d : ℕ) : ℕ := (partialQuotients a d).toFinset.sup id

/-- The residues `a < d` that are coprime to `d`. -/
def coprimeResidues (d : ℕ) : Finset ℕ := {a ∈ Finset.range d | d.Coprime a}

/-- Minimize the largest digit over coprime residues. For denominators at least two
these residues are positive. At one the only candidate is zero. At zero the set
is empty and the default value is zero. -/
def minmaxPartialQuotient (d : ℕ) : ℕ :=
  ((coprimeResidues d).image fun a ↦ maxPartialQuotient a d).min.untopD 0

/-- The supremum over all denominators, allowing infinity. -/
noncomputable def maxminmaxPartialQuotient : ℕ∞ :=
  ⨆ d, (minmaxPartialQuotient d : ℕ∞)

/-- The empty minimization defaults to zero. -/
theorem minmax_zero : minmaxPartialQuotient 0 = 0 := by decide +kernel

/-- The only coprime residue at 1 is zero. -/
theorem minmax_one : minmaxPartialQuotient 1 = 0 := by decide +kernel

/-- The two residues for 6 give maximum digits 6 and 5. -/
theorem minmax_six : minmaxPartialQuotient 6 = 5 := by decide +kernel

theorem maxPartialQuotient_le_iff {a q k : ℕ} (ha : a < q) :
    maxPartialQuotient a q ≤ k ↔ ∀ d ∈ partialQuotients q a, d ≤ k := by
  obtain _ | q := q
  · omega
  unfold maxPartialQuotient
  rw [partialQuotients, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, Finset.sup_le_iff]
  simp

/-- Passing to a coprime numerator strictly between zero and the denominator discards
only the initial zero of the continued fraction. -/
theorem minmax_le_iff {q k : ℕ} (hq : 2 ≤ q) :
    minmaxPartialQuotient q ≤ k ↔
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ ∀ d ∈ partialQuotients q a, d ≤ k := by
  let s := (coprimeResidues q).image fun a ↦ maxPartialQuotient a q
  have hs : s.Nonempty := by
    refine ⟨_, Finset.mem_image_of_mem _ (show 1 ∈ coprimeResidues q from ?_)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, Nat.coprime_one_right q⟩
  change s.min.untopD 0 ≤ k ↔ _
  rw [← Finset.coe_min' hs, WithTop.untopD_coe]
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.mp (s.min'_mem hs)
    obtain ⟨lt, co⟩ := Finset.mem_filter.mp ha
    have pos : 1 ≤ a := by
      by_contra! hn
      rw [show a = 0 by omega, Nat.coprime_zero_right] at co
      omega
    have hlt := Finset.mem_range.mp lt
    exact ⟨a, pos, hlt, co.symm, (maxPartialQuotient_le_iff hlt).mp (e ▸ h)⟩
  · rintro ⟨a, _, ha, co, h⟩
    have mem : a ∈ coprimeResidues q :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, co.symm⟩
    exact (s.min'_le _ (Finset.mem_image_of_mem _ mem)).trans
      ((maxPartialQuotient_le_iff ha).mpr h)

/-- Worst optimal digit bound on a set of denominators. -/
noncomputable def spectrum (S : ℕ → Prop) : ℕ∞ :=
  ⨆ q, ⨆ (_ : S q), (minmaxPartialQuotient q : ℕ∞)

/-- In any family containing 6, an upper bound of five is automatically optimal. -/
theorem spectrum_eq_five_iff {S : ℕ → Prop} (hs : S 6) :
    spectrum S = 5 ↔ ∀ q, S q → 2 ≤ q → minmaxPartialQuotient q ≤ 5 := by
  constructor
  · intro e q h _
    apply ENat.natCast_le_natCast.mp
    change _ ≤ (5 : ℕ∞)
    rw [← e]
    exact le_iSup_of_le q (le_iSup_of_le h le_rfl)
  · intro h
    apply le_antisymm
    · refine iSup_le fun q ↦ iSup_le fun hq ↦ (ENat.natCast_le_natCast (m := 5)).mpr ?_
      match q with
      | 0 => rw [minmax_zero]; decide
      | 1 => rw [minmax_one]; decide
      | q + 2 => exact h _ hq (by omega)
    · exact le_iSup_of_le 6 (le_iSup_of_le hs (by rw [minmax_six]; exact le_rfl))

/-- The sharp global statement in the convention with the initial zero removed. -/
theorem maxminmax_eq_five_iff :
    maxminmaxPartialQuotient = 5 ↔ ∀ q : ℕ, 2 ≤ q →
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ ∀ d ∈ partialQuotients q a, d ≤ 5 := by
  have e : maxminmaxPartialQuotient = spectrum (fun _ ↦ True) := by
    simp [maxminmaxPartialQuotient, spectrum]
  rw [e, spectrum_eq_five_iff trivial]
  exact ⟨fun h q hq ↦ (minmax_le_iff hq).mp (h q trivial hq),
    fun h q _ hq ↦ (minmax_le_iff hq).mpr (h q hq)⟩

/-- An arbitrary uniform bound, with the two degenerate denominators removed. -/
theorem maxminmax_le_iff (k : ℕ) :
    maxminmaxPartialQuotient ≤ (k : ℕ∞) ↔ ∀ q : ℕ, 2 ≤ q →
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ ∀ d ∈ partialQuotients q a, d ≤ k := by
  unfold maxminmaxPartialQuotient
  rw [iSup_le_iff]
  constructor
  · exact fun h q hq ↦ (minmax_le_iff hq).mp (ENat.natCast_le_natCast.mp (h q))
  · intro h q
    apply ENat.natCast_le_natCast.mpr
    match q with
    | 0 => rw [minmax_zero]; exact Nat.zero_le _
    | 1 => rw [minmax_one]; exact Nat.zero_le _
    | q + 2 => exact (minmax_le_iff (by omega)).mpr (h _ (by omega))

/-- Finiteness is equivalent to one bound uniform in every denominator. -/
theorem maxminmax_lt_top_iff :
    maxminmaxPartialQuotient < ⊤ ↔ ∃ k : ℕ, ∀ q : ℕ, 2 ≤ q →
      ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ a.Coprime q ∧ ∀ d ∈ partialQuotients q a, d ≤ k := by
  constructor
  · intro h
    obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨k, (maxminmax_le_iff k).mp e.ge⟩
  · rintro ⟨k, h⟩
    exact lt_of_le_of_lt ((maxminmax_le_iff k).mpr h) (ENat.natCast_lt_top k)

end ZarembaConjecture
