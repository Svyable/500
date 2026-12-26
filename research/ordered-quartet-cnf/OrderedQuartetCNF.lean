/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Std.Sat.CNF

/-!
# Ordered quartet orientation clauses

For points ordered by their first coordinate, two exact determinant identities
imply the four signed ternary clauses of the rank-three signotope rule. The
native CNF accepts exactly the eight local signatures; each has a realization
with integral coordinates. This is a local theorem, not global realizability.

Inspired by the quartet sign clauses in Grenfell et al., *Every 63 points
contain a convex heptagon*, Hexagon 2612.08083 (2026), whose code is MIT.
No donor source is reproduced and no numerical heptagon bound is asserted.
-/

@[expose] public section

namespace OrderedQuartetCNF

open Std.Sat

abbrev Point := ℝ × ℝ

def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def ordered (p q r s : Point) : Prop := p.1 < q.1 ∧ q.1 < r.1 ∧ r.1 < s.1

def generalPosition (p q r s : Point) : Prop :=
  orient p q r ≠ 0 ∧ orient p q s ≠ 0 ∧ orient p r s ≠ 0 ∧ orient q r s ≠ 0

noncomputable def sign (x : ℝ) : Bool := decide (0 < x)

/-- Direct positive-coefficient determinant identity, without division. -/
theorem orient013_identity (p q r s : Point) :
    (r.1 - p.1) * orient p q s =
      (s.1 - p.1) * orient p q r + (q.1 - p.1) * orient p r s := by
  unfold orient
  ring

/-- The second quartet identity. -/
theorem orient023_identity (p q r s : Point) :
    (r.1 - q.1) * orient p r s =
      (s.1 - r.1) * orient p q r + (r.1 - p.1) * orient q r s := by
  unfold orient
  ring

theorem positive_combo_preserves_sign {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : x ≠ 0) (hz : z ≠ 0)
    (h : a * y = b * x + c * z) (t : Bool)
    (hsx : sign x = t) (hsz : sign z = t) : sign y = t := by
  cases t with
  | false =>
    simp [sign] at hsx hsz ⊢
    have hxn : x < 0 := lt_of_le_of_ne hsx hx
    have hzn : z < 0 := lt_of_le_of_ne hsz hz
    by_contra! hy
    have hleft := mul_pos ha hy
    have hright1 := mul_neg_of_pos_of_neg hb hxn
    have hright2 := mul_neg_of_pos_of_neg hc hzn
    linarith only [h, hleft, hright1, hright2]
  | true =>
    simp [sign] at hsx hsz ⊢
    by_contra! hy
    have hleft := mul_nonpos_of_nonneg_of_nonpos ha.le hy
    have hright1 := mul_pos hb hsx
    have hright2 := mul_pos hc hsz
    linarith only [h, hleft, hright1, hright2]

inductive Var
  | t012 | t013 | t023 | t123
  deriving DecidableEq

def assignment (a b c d : Bool) : Var → Bool
  | .t012 => a | .t013 => b | .t023 => c | .t123 => d

/-- A positively polarized clause, or its sign-reversed copy. -/
def clause₁ (t : Bool) : CNF.Clause Var :=
  ((CNF.Clause.empty.add .t012 (!t)).add .t023 (!t)).add .t013 t

def clause₂ (t : Bool) : CNF.Clause Var :=
  ((CNF.Clause.empty.add .t012 (!t)).add .t123 (!t)).add .t023 t

def formula : CNF Var :=
  (((CNF.empty.add (clause₁ true)).add (clause₁ false)).add (clause₂ true)).add (clause₂ false)

def oneChange (a b c d : Bool) : Prop :=
  (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)

theorem sat_iff_oneChange (a b c d : Bool) :
    formula.Sat (assignment a b c d) ↔ oneChange a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [formula, clause₁, clause₂, assignment, oneChange]

theorem sat_iff_rules (a b c d : Bool) :
    formula.Sat (assignment a b c d) ↔
      (∀ t : Bool, a = t → c = t → b = t) ∧
      (∀ t : Bool, a = t → d = t → c = t) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [formula, clause₁, clause₂, assignment]

noncomputable def geometryAssignment (p q r s : Point) : Var → Bool :=
  assignment (sign (orient p q r)) (sign (orient p q s)) (sign (orient p r s))
    (sign (orient q r s))

/-- Soundness for actual real coordinates in general position. -/
theorem geometry_sat (p q r s : Point) (ho : ordered p q r s)
    (hg : generalPosition p q r s) : formula.Sat (geometryAssignment p q r s) := by
  obtain ⟨hpq, hqr, hrs⟩ := ho
  obtain ⟨h012, _, h023, h123⟩ := hg
  apply (sat_iff_rules _ _ _ _).mpr
  constructor
  · intro t h1 h2
    exact positive_combo_preserves_sign (sub_pos.mpr (hpq.trans hqr))
      (sub_pos.mpr ((hpq.trans hqr).trans hrs)) (sub_pos.mpr hpq)
      h012 h023 (orient013_identity p q r s) t h1 h2
  · intro t h1 h2
    exact positive_combo_preserves_sign (sub_pos.mpr hqr) (sub_pos.mpr hrs)
      (sub_pos.mpr (hpq.trans hqr)) h012 h123 (orient023_identity p q r s) t h1 h2

/-- Every satisfying quartet is realized with x-coordinates 0,1,2,3 and
small integral y-coordinates; this does not assert global realization. -/
theorem integer_realization (a b c d : Bool) (h : formula.Sat (assignment a b c d)) :
    ∃ y₁ y₂ y₃ : ℤ,
      generalPosition (0, 0) (1, y₁) (2, y₂) (3, y₃) ∧
      geometryAssignment (0, 0) (1, y₁) (2, y₂) (3, y₃) = assignment a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sat_iff_oneChange, oneChange] at h
  · refine ⟨1, 1, 0, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨2, 0, -1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨1, 0, 1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨0, -1, 1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨0, 1, -1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨-1, 0, -1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨-2, 0, 1, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]
  · refine ⟨-1, -1, 0, ?_, ?_⟩
    · norm_num [generalPosition, orient]
    · funext v; cases v <;> norm_num [geometryAssignment, assignment, orient, sign]

/-- Boolean signs alone cannot certify general position: four collinear points
have the constant negative-or-zero encoding, accepted by the clauses. -/
theorem collinear_control :
    formula.Sat (geometryAssignment (0, 0) (1, 0) (2, 0) (3, 0)) ∧
      ¬ generalPosition (0, 0) (1, 0) (2, 0) (3, 0) := by
  norm_num [geometryAssignment, formula, clause₁, clause₂, assignment, orient, sign, generalPosition]

/-- One genuine ordered quartet is rejected if the middle two sign labels are
swapped. This catches an ordering bug that changes the intended encoding. -/
theorem order_control :
    generalPosition (0, 0) (1, -1) (2, 0) (3, -1) ∧
      ¬ formula.Sat (assignment (sign (orient (0, 0) (1, -1) (2, 0)))
        (sign (orient (0, 0) (2, 0) (3, -1))) (sign (orient (0, 0) (1, -1) (3, -1)))
        (sign (orient (1, -1) (2, 0) (3, -1)))) := by
  norm_num [formula, clause₁, clause₂, assignment, orient, sign, generalPosition]

end OrderedQuartetCNF

#print axioms OrderedQuartetCNF.orient013_identity
#print axioms OrderedQuartetCNF.orient023_identity
#print axioms OrderedQuartetCNF.positive_combo_preserves_sign
#print axioms OrderedQuartetCNF.sat_iff_oneChange
#print axioms OrderedQuartetCNF.sat_iff_rules
#print axioms OrderedQuartetCNF.geometry_sat
#print axioms OrderedQuartetCNF.integer_realization
#print axioms OrderedQuartetCNF.collinear_control
#print axioms OrderedQuartetCNF.order_control
