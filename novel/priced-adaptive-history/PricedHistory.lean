/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Priced support of finite adaptive history trees

A finite forest is represented by its first node, its child forest, and its
remaining sibling forest. A node carries already mass-weighted gain and
cost. A deterministic stopping policy either excludes a node and its
entire child forest, or expands it and chooses policies for its children.
Sibling decisions remain independent.

The price-subtracted gain has an attained Bellman maximum. Its exact
additive slack identifies which stopping choices lose priced gain.
Uniform local rates and saturation are consequences, not assumptions of
the recursion. No probabilistic, quantum-memory, biological or infinite-
horizon interpretation is built into the definitions.
-/

namespace PricedHistory

/-- First-child/next-sibling representation of a finite, arbitrarily branching forest.
The real labels are local mass-weighted gain and cost, rather than conditional means. -/
inductive Forest where
  | nil : Forest
  | node (gain cost : ℝ) (children siblings : Forest) : Forest

/-- A deterministic prefix pruning. Stopping excludes the complete descendant forest,
but leaves all siblings available. Expanding includes the node and permits child choices. -/
inductive Policy : Forest → Type where
  | empty : Policy .nil
  | stop {g c : ℝ} {children siblings : Forest} (later : Policy siblings) :
      Policy (.node g c children siblings)
  | expand {g c : ℝ} {children siblings : Forest}
      (inside : Policy children) (later : Policy siblings) :
      Policy (.node g c children siblings)

/-- Total gain of precisely the expanded nodes. -/
def gain {t : Forest} (p : Policy t) : ℝ :=
  match p with
  | .empty => 0
  | .stop q => gain q
  | @Policy.expand g _ _ _ p q => g + gain p + gain q

/-- Total cost of precisely the expanded nodes. -/
def cost {t : Forest} (p : Policy t) : ℝ :=
  match p with
  | .empty => 0
  | .stop q => cost q
  | @Policy.expand _ c _ _ p q => c + cost p + cost q

/-- Gain less a linear charge for observation cost. -/
def net (price : ℝ) {t : Forest} (p : Policy t) : ℝ :=
  gain p - price * cost p

@[simp] theorem net_empty (price : ℝ) : net price Policy.empty = 0 := by
  simp [net, gain, cost]

@[simp] theorem net_stop (price g c : ℝ) (children siblings : Forest)
    (q : Policy siblings) :
    net price (Policy.stop (g := g) (c := c) (children := children) q) = net price q := rfl

@[simp] theorem net_expand (price g c : ℝ) (children siblings : Forest)
    (p : Policy children) (q : Policy siblings) :
    net price (Policy.expand (g := g) (c := c) p q) =
      g - price * c + net price p + net price q := by
  simp only [net, gain, cost]
  ring

/-- Priced Bellman support: compare stopping now to paying the node charge
and then earning the optimal priced gain in its children. Add independent siblings. -/
def value (price : ℝ) : Forest → ℝ
  | .nil => 0
  | .node g c children siblings =>
      max 0 (g - price * c + value price children) + value price siblings

/-- Single-root Bellman recurrence. -/
theorem root_recurrence (price g c : ℝ) (children : Forest) :
    value price (.node g c children .nil) = max 0 (g - price * c + value price children) := by
  simp [value]

theorem value_nonneg (price : ℝ) (t : Forest) : 0 ≤ value price t := by
  induction t with
  | nil => simp [value]
  | node g c ch si _ ih =>
    exact add_nonneg (le_max_left 0 _) ih

/-- A concrete optimal policy obtained by recursively applying the priced comparison. -/
noncomputable def best (price : ℝ) (t : Forest) : Policy t :=
  match t with
  | .nil => .empty
  | .node g c ch si =>
      if 0 ≤ g - price * c + value price ch then
        .expand (best price ch) (best price si)
      else .stop (best price si)

/-- Stop at every root in the current forest, thereby excluding all descendants. -/
def stopAll (t : Forest) : Policy t :=
  match t with
  | .nil => .empty
  | .node _ _ _ si => .stop (stopAll si)

/-- The immediate-stopping policy has exactly zero gain and zero cost. -/
theorem stopAll_zero (t : Forest) : gain (stopAll t) = 0 ∧ cost (stopAll t) = 0 := by
  induction t with
  | nil => simp [stopAll, gain, cost]
  | node g c ch si _ ih => simpa [stopAll, gain, cost] using ih

/-- The recursive stopping policy really attains its Bellman support. -/
theorem best_attains (price : ℝ) (t : Forest) : net price (best price t) = value price t := by
  induction t with
  | nil => simp [best, value]
  | node g c ch si ihch ihsi =>
    rw [best]
    split
    · rename_i h
      rw [net_expand, ihch, ihsi, value, max_eq_right h]
    · rename_i h
      rw [net_stop, ihsi, value, max_eq_left (le_of_not_ge h), zero_add]

/-- The local optimality loss at each visited decision, plus the losses in its chosen
descendants and siblings. Stopping pays the positive part of the foregone expansion;
expanding pays the negative part of that same opportunity. -/
def slack (price : ℝ) {t : Forest} (p : Policy t) : ℝ :=
  match p with
  | .empty => 0
  | @Policy.stop g c ch _ q => max 0 (g - price * c + value price ch) + slack price q
  | @Policy.expand g c ch _ p q =>
      max 0 (g - price * c + value price ch) - (g - price * c + value price ch) +
        slack price p + slack price q

/-- Slack is never a credit: every component is a nonnegative missed opportunity. -/
theorem slack_nonneg (price : ℝ) {t : Forest} (p : Policy t) : 0 ≤ slack price p := by
  induction p with
  | empty => simp [slack]
  | @stop g c ch si q ih =>
    exact add_nonneg (le_max_left 0 _) ih
  | @expand g c ch si p q ihp ihq =>
    exact add_nonneg (add_nonneg (sub_nonneg.mpr (le_max_right 0 _)) ihp) ihq

/-- The priced loss is exactly the sum of local decision slack, with no slack
assigned below a stopping node. -/
theorem slack_exact (price : ℝ) {t : Forest} (p : Policy t) :
    value price t - net price p = slack price p := by
  induction p with
  | empty => simp [value, slack]
  | @stop g c ch si q ih =>
    rw [value, net_stop, slack, ← ih]
    ring
  | @expand g c ch si p q ihp ihq =>
    rw [value, net_expand, slack, ← ihp, ← ihq]
    ring

theorem net_le_value (price : ℝ) {t : Forest} (p : Policy t) :
    net price p ≤ value price t := by
  linarith [slack_exact price p, slack_nonneg price p]

/-- The exact affine upper certificate for every deterministic stopping policy. -/
theorem gain_le_price_cost_add_value (price : ℝ) {t : Forest} (p : Policy t) :
    gain p ≤ price * cost p + value price t := by
  have h := net_le_value price p
  unfold net at h
  linarith

/-- The complete equality condition for the priced certificate. -/
theorem gain_eq_price_cost_add_value_iff (price : ℝ) {t : Forest} (p : Policy t) :
    gain p = price * cost p + value price t ↔ slack price p = 0 := by
  have h := slack_exact price p
  unfold net at h
  constructor <;> intro he <;> linarith

/-- There is a single deterministic pruning attaining the affine upper certificate. -/
theorem support_attained (price : ℝ) (t : Forest) :
    ∃ p : Policy t, gain p = price * cost p + value price t := by
  refine ⟨best price t, ?_⟩
  have h := best_attains price t
  unfold net at h
  linarith

/-- Largest actual priced gain, not merely an upper bound on all policies. -/
theorem support_isGreatest (price : ℝ) (t : Forest) :
    IsGreatest {x : ℝ | ∃ p : Policy t, net price p = x} (value price t) := by
  refine ⟨⟨best price t, best_attains price t⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact net_le_value price p

/-- A property of all local gain/cost labels in the forest. -/
def AllNodes (R : ℝ → ℝ → Prop) : Forest → Prop
  | .nil => True
  | .node g c ch si => R g c ∧ AllNodes R ch ∧ AllNodes R si

/-- Nonnegative local costs imply nonnegative actual stopping costs. -/
theorem policy_cost_nonneg {t : Forest} (p : Policy t) (h : AllNodes (fun _ c => 0 ≤ c) t) :
    0 ≤ cost p := by
  induction p with
  | empty => simp [cost]
  | @stop g c ch si q ih =>
    exact ih h.2.2
  | @expand g c ch si p q ihp ihq =>
    exact add_nonneg (add_nonneg h.1 (ihp h.2.1)) (ihq h.2.2)

/-- A uniform local rate cap makes the priced support zero. -/
theorem value_zero_of_rate (price : ℝ) (t : Forest)
    (h : AllNodes (fun g c => g ≤ price * c) t) : value price t = 0 := by
  induction t with
  | nil => rfl
  | node g c ch si ihch ihsi =>
    rw [value, ihch h.2.1, ihsi h.2.2, add_zero, add_zero,
      max_eq_left (sub_nonpos.mpr h.1)]

/-- Constant capacity bound for every stopping policy, even if it chooses
an observation depth using its observed history. -/
theorem gain_le_price_cost_of_rate (price : ℝ) {t : Forest} (p : Policy t)
    (h : AllNodes (fun g c => g ≤ price * c) t) : gain p ≤ price * cost p := by
  have hb := gain_le_price_cost_add_value price p
  rwa [value_zero_of_rate price t h, add_zero] at hb

/-- Nonnegative actual cost and the global rate bound from the two local checks. -/
theorem nonnegative_rate_budget (price : ℝ) {t : Forest} (p : Policy t)
    (hc : AllNodes (fun _ c => 0 ≤ c) t)
    (hr : AllNodes (fun g c => g ≤ price * c) t) :
    0 ≤ cost p ∧ gain p ≤ price * cost p :=
  ⟨policy_cost_nonneg p hc, gain_le_price_cost_of_rate price p hr⟩

/-- When every local charge is saturated, every pruning attains the same
priced gain zero, including immediate stopping. -/
theorem saturation_all_policies (price : ℝ) {t : Forest} (p : Policy t)
    (h : AllNodes (fun g c => g = price * c) t) : gain p = price * cost p := by
  have hn : net price p = 0 := by
    induction p with
    | empty => simp
    | @stop g c ch si q ih =>
      rw [net_stop, ih h.2.2]
    | @expand g c ch si p q ihp ihq =>
      rw [net_expand, h.1, ihp h.2.1, ihq h.2.2]
      ring
  unfold net at hn
  linarith

/-- Increasing the observation price cannot increase optimal priced gain
when costs are nonnegative. -/
theorem value_antitone_price (p q : ℝ) (hprice : p ≤ q) (t : Forest)
    (hc : AllNodes (fun _ c => 0 ≤ c) t) : value q t ≤ value p t := by
  let opt := best q t
  have hcost := policy_cost_nonneg opt hc
  calc
    value q t = net q opt := (best_attains q t).symm
    _ ≤ net p opt := by
      unfold net
      linarith [mul_le_mul_of_nonneg_right hprice hcost]
    _ ≤ value p t := net_le_value p opt

/-- The best priced gain is convex in price: it is the attained upper
envelope of the affine gain-minus-cost functions of all prunings. -/
theorem value_convex_price (p q θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (t : Forest) :
    value (θ * p + (1 - θ) * q) t ≤ θ * value p t + (1 - θ) * value q t := by
  let r := θ * p + (1 - θ) * q
  let opt := best r t
  calc
    value r t = net r opt := (best_attains r t).symm
    _ = θ * net p opt + (1 - θ) * net q opt := by
      unfold net r
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (net_le_value p opt) hθ)
      (mul_le_mul_of_nonneg_left (net_le_value q opt) (sub_nonneg.mpr hθ'))

/-- A root with negative immediate priced gain leads to a valuable child. -/
def delayed : Forest := .node 0 1 (.node 3 1 .nil .nil) .nil

/-- Expand both the root and its child. -/
def payBoth : Policy delayed := .expand (.expand .empty .empty) .empty

/-- Stop immediately at the root. -/
def stopEarly : Policy delayed := .stop .empty

/-- The myopic rule is false: its root loses one, but paying that root
buys two units of future priced gain. The whole policy earns one, sharply. -/
theorem nonmyopic_control :
    (0 : ℝ) - 1 * 1 < 0 ∧
      net 1 stopEarly = 0 ∧ net 1 payBoth = 1 ∧ value 1 delayed = 1 := by
  norm_num [stopEarly, payBoth, delayed, net, gain, cost, value]

end PricedHistory

#print axioms PricedHistory.root_recurrence
#print axioms PricedHistory.value_nonneg
#print axioms PricedHistory.stopAll_zero
#print axioms PricedHistory.best_attains
#print axioms PricedHistory.slack_nonneg
#print axioms PricedHistory.slack_exact
#print axioms PricedHistory.net_le_value
#print axioms PricedHistory.gain_le_price_cost_add_value
#print axioms PricedHistory.gain_eq_price_cost_add_value_iff
#print axioms PricedHistory.support_attained
#print axioms PricedHistory.support_isGreatest
#print axioms PricedHistory.policy_cost_nonneg
#print axioms PricedHistory.value_zero_of_rate
#print axioms PricedHistory.gain_le_price_cost_of_rate
#print axioms PricedHistory.nonnegative_rate_budget
#print axioms PricedHistory.saturation_all_policies
#print axioms PricedHistory.value_antitone_price
#print axioms PricedHistory.value_convex_price
#print axioms PricedHistory.nonmyopic_control
