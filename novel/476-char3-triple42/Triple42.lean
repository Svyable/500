import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Rota rank six, characteristic three: the `H` flag witness

Companion to `novel/476-char3-H` (six-mark form `F`, four-operator
reduction `H`, merged PR #210) and `novel/476-triple-divided`
(divided triple count `G`).  This file certifies the exact
`H`-witness for the common-flag case, in a form that isolates what
the general four-basis problem still needs:

* if `B0, B1, B2, B3` are upper triangular (diagonal in bases
  adapted to one common flag, in the coordinates of that flag),
  then `H` depends only on the four diagonal vectors
  (`H_upper_triangular`): pair traces and `4`-cycle traces of
  upper-triangular products read off the diagonal;
* consequently the explicit diagonal patterns
  `(1,-1,0,0,0,0)`, `(1,-1,0,0,0,0)`, `(0,0,1,-1,0,0)`,
  `(0,0,1,-1,0,0)` over `ZMod 3` give trace-zero `B i` with
  `H B0 B1 B2 B3 = 2 ≠ 0` for *every* choice of strictly upper
  entries (`H_flag_witness`).

Scope, exact: this is the common-flag case only.  It does not prove
an `H ≠ 0` witness for arbitrary four char-3 bases, and nothing
here touches arbitrary rank-six matroids.  The computational side
of this lane (`check.cpp`, `check.py`) hill-climbs the
triple-rigidity objective over `F₃` and finds minimum observed
nonconstant-repartition count `42`, never `0`; see the README.
-/

namespace Triple42

open Matrix Finset

variable {K : Type*} [Field K]

/-- The four-operator form from `novel/476-char3-H`: twice the sum
over the three pairings of products of pair traces, plus the sum
over the six cyclic orderings of `4`-cycle traces. -/
noncomputable def H (B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K) : K :=
    2 * (B0 * B1).trace * (B2 * B3).trace +
    2 * (B0 * B2).trace * (B1 * B3).trace +
    2 * (B0 * B3).trace * (B1 * B2).trace +
    (B0 * B1 * B2 * B3).trace +
    (B0 * B1 * B3 * B2).trace +
    (B0 * B2 * B1 * B3).trace +
    (B0 * B2 * B3 * B1).trace +
    (B0 * B3 * B1 * B2).trace +
    (B0 * B3 * B2 * B1).trace

/-- Upper triangular in the standard coordinates: entries below
the diagonal vanish. -/
def UpperTri (B : Matrix (Fin 6) (Fin 6) K) : Prop :=
  ∀ i j : Fin 6, j < i → B i j = 0

theorem diag_mul_upper {B C : Matrix (Fin 6) (Fin 6) K}
    (hB : UpperTri B) (hC : UpperTri C) (a : Fin 6) :
    (B * C) a a = B a a * C a a := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single a
  · intro k _ hk
    rcases lt_trichotomy k a with h | h | h
    · rw [hB a k h, zero_mul]
    · exact absurd h hk
    · rw [hC k a h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem upper_mul {B C : Matrix (Fin 6) (Fin 6) K}
    (hB : UpperTri B) (hC : UpperTri C) : UpperTri (B * C) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with h | h
  · rw [hB i k h, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij h
    rw [hC k j hjk, mul_zero]

theorem trace_mul_upper {B C : Matrix (Fin 6) (Fin 6) K}
    (hB : UpperTri B) (hC : UpperTri C) :
    (B * C).trace = ∑ a, B a a * C a a := by
  rw [Matrix.trace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag_apply, diag_mul_upper hB hC]

theorem trace_mul4_upper {B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K}
    (h0 : UpperTri B0) (h1 : UpperTri B1) (h2 : UpperTri B2)
    (h3 : UpperTri B3) :
    (B0 * B1 * B2 * B3).trace = ∑ a, B0 a a * B1 a a * B2 a a * B3 a a := by
  have h012 : UpperTri (B0 * B1 * B2) := upper_mul (upper_mul h0 h1) h2
  rw [trace_mul_upper h012 h3]
  apply Finset.sum_congr rfl
  intro a _
  rw [diag_mul_upper (upper_mul h0 h1) h2, diag_mul_upper h0 h1]

/-- In characteristic three, `H` of upper-triangular matrices
depends only on the diagonals: the six `4`-cycle traces all equal
the diagonal product sum, and `6 = 0`. -/
theorem H_upper_triangular [CharP K 3]
    {B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) K}
    (h0 : UpperTri B0) (h1 : UpperTri B1) (h2 : UpperTri B2)
    (h3 : UpperTri B3) :
    H B0 B1 B2 B3 =
      2 * ((∑ a, B0 a a * B1 a a) * (∑ a, B2 a a * B3 a a) +
           (∑ a, B0 a a * B2 a a) * (∑ a, B1 a a * B3 a a) +
           (∑ a, B0 a a * B3 a a) * (∑ a, B1 a a * B2 a a)) := by
  have hchar3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h6 : (6 : K) = 0 := by linear_combination 2 * hchar3
  unfold H
  rw [trace_mul_upper h0 h1, trace_mul_upper h2 h3,
      trace_mul_upper h0 h2, trace_mul_upper h1 h3,
      trace_mul_upper h0 h3, trace_mul_upper h1 h2,
      trace_mul4_upper h0 h1 h2 h3, trace_mul4_upper h0 h1 h3 h2,
      trace_mul4_upper h0 h2 h1 h3, trace_mul4_upper h0 h2 h3 h1,
      trace_mul4_upper h0 h3 h1 h2, trace_mul4_upper h0 h3 h2 h1]
  have hcyc : (∑ a, B0 a a * B1 a a * B2 a a * B3 a a) +
        (∑ a, B0 a a * B1 a a * B3 a a * B2 a a) +
        (∑ a, B0 a a * B2 a a * B1 a a * B3 a a) +
        (∑ a, B0 a a * B2 a a * B3 a a * B1 a a) +
        (∑ a, B0 a a * B3 a a * B1 a a * B2 a a) +
        (∑ a, B0 a a * B3 a a * B2 a a * B1 a a) = 0 := by
    have c1 : (∑ a, B0 a a * B1 a a * B3 a a * B2 a a) =
        ∑ a, B0 a a * B1 a a * B2 a a * B3 a a :=
      Finset.sum_congr rfl fun a _ => by ring
    have c2 : (∑ a, B0 a a * B2 a a * B1 a a * B3 a a) =
        ∑ a, B0 a a * B1 a a * B2 a a * B3 a a :=
      Finset.sum_congr rfl fun a _ => by ring
    have c3 : (∑ a, B0 a a * B2 a a * B3 a a * B1 a a) =
        ∑ a, B0 a a * B1 a a * B2 a a * B3 a a :=
      Finset.sum_congr rfl fun a _ => by ring
    have c4 : (∑ a, B0 a a * B3 a a * B1 a a * B2 a a) =
        ∑ a, B0 a a * B1 a a * B2 a a * B3 a a :=
      Finset.sum_congr rfl fun a _ => by ring
    have c5 : (∑ a, B0 a a * B3 a a * B2 a a * B1 a a) =
        ∑ a, B0 a a * B1 a a * B2 a a * B3 a a :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [c1, c2, c3, c4, c5]
    have hsix : ∀ S : K, S + S + S + S + S + S = 6 * S := fun S => by ring
    rw [hsix, h6, zero_mul]
  linear_combination hcyc

/-- The flag witness: upper-triangular trace-zero matrices over
`ZMod 3` with the stated diagonals have `H = 2`, whatever their
strictly upper entries are. -/
theorem H_flag_witness
    {B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) (ZMod 3)}
    (h0 : UpperTri B0) (h1 : UpperTri B1) (h2 : UpperTri B2)
    (h3 : UpperTri B3)
    (d0 : ∀ a, B0 a a = ![1, 2, 0, 0, 0, 0] a)
    (d1 : ∀ a, B1 a a = ![1, 2, 0, 0, 0, 0] a)
    (d2 : ∀ a, B2 a a = ![0, 0, 1, 2, 0, 0] a)
    (d3 : ∀ a, B3 a a = ![0, 0, 1, 2, 0, 0] a) :
    B0.trace = 0 ∧ B1.trace = 0 ∧ B2.trace = 0 ∧ B3.trace = 0 ∧
      H B0 B1 B2 B3 = 2 := by
  have htr : ∀ (B : Matrix (Fin 6) (Fin 6) (ZMod 3)) (d : Fin 6 → ZMod 3),
      (∀ a, B a a = d a) → B.trace = ∑ a, d a := by
    intro B d hd
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.diag_apply, hd a]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [htr B0 _ d0]; decide
  · rw [htr B1 _ d1]; decide
  · rw [htr B2 _ d2]; decide
  · rw [htr B3 _ d3]; decide
  · rw [H_upper_triangular h0 h1 h2 h3]
    have e : ∀ (B C : Matrix (Fin 6) (Fin 6) (ZMod 3))
        (d e : Fin 6 → ZMod 3),
        (∀ a, B a a = d a) → (∀ a, C a a = e a) →
        (∑ a, B a a * C a a) = ∑ a, d a * e a := by
      intro B C d e hd he
      apply Finset.sum_congr rfl
      intro a _
      rw [hd a, he a]
    rw [e B0 B1 _ _ d0 d1, e B2 B3 _ _ d2 d3, e B0 B2 _ _ d0 d2,
        e B1 B3 _ _ d1 d3, e B0 B3 _ _ d0 d3, e B1 B2 _ _ d1 d2]
    decide

/-- Falsifier control: the diagonal patterns are load-bearing.
With all four diagonals equal to the first pattern, `H = 0` for
upper-triangular matrices over `ZMod 3`. -/
theorem H_flag_equal_diagonals_vanish
    {B0 B1 B2 B3 : Matrix (Fin 6) (Fin 6) (ZMod 3)}
    (h0 : UpperTri B0) (h1 : UpperTri B1) (h2 : UpperTri B2)
    (h3 : UpperTri B3)
    (d0 : ∀ a, B0 a a = ![1, 2, 0, 0, 0, 0] a)
    (d1 : ∀ a, B1 a a = ![1, 2, 0, 0, 0, 0] a)
    (d2 : ∀ a, B2 a a = ![1, 2, 0, 0, 0, 0] a)
    (d3 : ∀ a, B3 a a = ![1, 2, 0, 0, 0, 0] a) :
    H B0 B1 B2 B3 = 0 := by
  rw [H_upper_triangular h0 h1 h2 h3]
  have e : ∀ (B C : Matrix (Fin 6) (Fin 6) (ZMod 3))
      (d e : Fin 6 → ZMod 3),
      (∀ a, B a a = d a) → (∀ a, C a a = e a) →
      (∑ a, B a a * C a a) = ∑ a, d a * e a := by
    intro B C d e hd he
    apply Finset.sum_congr rfl
    intro a _
    rw [hd a, he a]
  rw [e B0 B1 _ _ d0 d1, e B2 B3 _ _ d2 d3, e B0 B2 _ _ d0 d2,
      e B1 B3 _ _ d1 d3, e B0 B3 _ _ d0 d3, e B1 B2 _ _ d1 d2]
  decide

#print axioms H_upper_triangular
#print axioms H_flag_witness
#print axioms H_flag_equal_diagonals_vanish

end Triple42
