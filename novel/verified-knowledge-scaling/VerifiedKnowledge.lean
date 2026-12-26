/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! An abstract ledger of distinct verified facts. The results are
conditional arithmetic and finite-set laws, not empirical model scaling
claims. K is a cumulative count at discrete time t and V is a uniform
upper bound on newly verified facts per step. -/
namespace VerifiedKnowledge
open Finset

/-- A local proportional-growth certificate telescopes
without division or a continuous approximation. -/
theorem ratio_iterate (K : ℕ→ℕ) (a b : ℕ) :
    ∀ t : ℕ, (∀ i<t,a*K i≤b*K (i+1)) → a^t*K 0≤b^t*K t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hprev := ih (fun i hi=>h i (by omega))
    have hnow := h n (by omega)
    calc
      a^(n+1)*K 0=a*(a^n*K 0) := by rw [pow_succ]; ac_rfl
      _≤a*(b^n*K n):=Nat.mul_le_mul_left a hprev
      _=b^n*(a*K n):=by ac_rfl
      _≤b^n*(b*K (n+1)):=Nat.mul_le_mul_left _ hnow
      _=b^(n+1)*K (n+1):=by rw [pow_succ]; ac_rfl

/-- Uniform fresh-verification budget has an exact linear ceiling. -/
theorem linear_cap (K : ℕ→ℕ) (V : ℕ) :
    ∀ t : ℕ, (∀ i<t,K (i+1)≤K i+V) → K t≤K 0+t*V := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hp:=ih (fun i hi=>h i (by omega))
    have hn:=h n (by omega)
    rw [Nat.succ_mul]
    omega

/-- Both certificates must hold on the same trajectory and horizon. -/
theorem finite_horizon_ceiling (K : ℕ→ℕ) (a b V t : ℕ)
    (growth : ∀ i<t,a*K i≤b*K (i+1))
    (budget : ∀ i<t,K (i+1)≤K i+V) :
    a^t*K 0≤b^t*(K 0+t*V) :=
  (ratio_iterate K a b t growth).trans
    (Nat.mul_le_mul_left _ (linear_cap K V t budget))

/-- A strictly larger numerator forces a strict integer increment
from any nonzero current count. -/
theorem ratio_strict_step {a b x y : ℕ} (ha:b<a) (hx:0<x) (h:a*x≤b*y) : x<y := by
  by_contra! hxy
  have hle:=Nat.mul_le_mul_left b hxy
  have hlt:=Nat.mul_lt_mul_of_pos_right ha hx
  omega

theorem strict_lower (K : ℕ→ℕ) (a b : ℕ) (ha:b<a) (h0:0<K 0) :
    ∀ t : ℕ, (∀ i<t,a*K i≤b*K (i+1)) → K 0+t≤K t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hp:=ih (fun i hi=>h i (by omega))
    have hn:=ratio_strict_step ha (by omega : 0<K n) (h n (by omega))
    omega

/-- The current stock consumes proportional verification capacity.
This is stronger than simply requiring at least one new fact. -/
theorem local_capacity {a b x y V : ℕ} (ha:b≤a)
    (growth:a*x≤b*y) (budget:y≤x+V) :
    (a-b)*x≤b*V := by
  have he : (a-b)+b=a:=Nat.sub_add_cancel ha
  have h1 : (a-b)*x+b*x=a*x:=by rw [←Nat.add_mul,he]
  have h2:=Nat.mul_le_mul_left b budget
  rw [Nat.mul_add] at h2
  omega

/-- For h positive certified transitions, their last starting stock
already pays the proportional capacity. No asymptotic argument needed. -/
theorem finite_proportional_capacity (K : ℕ→ℕ) (a b V h : ℕ)
    (ha:b<a) (h0:0<K 0) (hh:0<h)
    (growth:∀ i<h,a*K i≤b*K (i+1))
    (budget:∀ i<h,K (i+1)≤K i+V) :
    (a-b)*(K 0+(h-1))≤b*V := by
  have hl:=strict_lower K a b ha h0 (h-1) (fun i hi=>growth i (by omega))
  have hcap:=local_capacity ha.le (growth (h-1) (by omega)) (budget (h-1) (by omega))
  exact (Nat.mul_le_mul_left _ hl).trans hcap

/-- An unbounded horizon of strict proportional growth is incompatible
with a fixed fresh-fact budget and a positive seed. This also follows
for natural a,b without needing to assume b is positive. -/
theorem no_perpetual_growth (K : ℕ→ℕ) (a b V : ℕ)
    (ha:b<a) (h0:0<K 0) :
    ¬ ((∀ t,a*K t≤b*K (t+1)) ∧ (∀ t,K (t+1)≤K t+V)) := by
  rintro ⟨growth,budget⟩
  have h:=finite_proportional_capacity K a b V (b*V+1) ha h0 (by omega)
    (fun i _=>growth i) (fun i _=>budget i)
  have hle:=Nat.mul_le_mul_right (K 0+(b*V+1-1)) (show 1≤a-b by omega)
  rw [one_mul] at hle
  have hbad:=hle.trans h
  omega

/-- Exact finite control: starting at one fact and doubling,
a budget of ten fresh facts permits four transitions, but not five.
The local capacity jaw is tighter than the aggregate ceiling alone. -/
theorem doubling_five_impossible (K : ℕ→ℕ) (h0:K 0=1)
    (growth:∀ i<5,2*K i≤K (i+1))
    (budget:∀ i<5,K (i+1)≤K i+10) : False := by
  have h4:=ratio_iterate K 2 1 4 (fun i hi=>by simpa using growth i (by omega))
  have hc:=local_capacity (a:=2) (b:=1) (x:=K 4) (y:=K 5) (V:=10)
    (by decide) (by simpa using growth 4 (by decide)) (budget 4 (by decide))
  change 16*K 0≤1*K 4 at h4
  change 1*K 4≤10 at hc
  omega

theorem doubling_four_attained :
    ∃ K:ℕ→ℕ, K 0=1 ∧ (∀ i<4,2*K i≤K (i+1)) ∧
      (∀ i<4,K (i+1)≤K i+10) := by
  refine ⟨fun t=>2^t,rfl,?_,?_⟩
  · intro i hi
    have h:i=0∨i=1∨i=2∨i=3:=by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have h:i=0∨i=1∨i=2∨i=3:=by omega
    rcases h with rfl|rfl|rfl|rfl <;> decide

/-- All costs in one common unit; C is one-time preparation,
p per-call preparation without reuse and r the same recurring cost. -/
def freshCost (m p r : ℕ) : ℕ := m*(p+r)
def sharedCost (m C r : ℕ) : ℕ := C+m*r

theorem reuse_break_even (m p r C : ℕ) :
    sharedCost m C r≤freshCost m p r ↔ C≤m*p := by
  unfold sharedCost freshCost
  rw [Nat.mul_add]
  omega

theorem reuse_strict (m p r C : ℕ) :
    sharedCost m C r<freshCost m p r ↔ C<m*p := by
  unfold sharedCost freshCost
  rw [Nat.mul_add]
  omega

theorem reuse_savings (m p r C : ℕ) (h:C≤m*p) :
    sharedCost m C r+(m*p-C)=freshCost m p r := by
  unfold sharedCost freshCost
  rw [Nat.mul_add]
  omega

section Distinct
variable {α : Type*} [DecidableEq α]

/-- Only incoming facts outside the existing ledger contribute new
distinct verified facts. Certification itself is an external premise. -/
theorem fresh_card (known incoming : Finset α) :
    (known∪incoming).card=known.card+(incoming\known).card := by
  have h:=card_sdiff_add_card incoming known
  rw [union_comm] at h
  omega

theorem fresh_iff_growth (known incoming : Finset α) :
    known.card<(known∪incoming).card ↔ (incoming\known).Nonempty := by
  rw [fresh_card,←card_pos]
  omega


/-- Exact accumulated distinct count over the verified union ledger.
Each batch pays only for facts not already certified at its own time. -/
theorem distinct_ledger_exact (L B : ℕ→Finset α) :
    ∀ t : ℕ, (∀ i<t,L (i+1)=L i∪B i) →
      (L t).card=(L 0).card+∑ i∈range t,(B i\L i).card := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have hp:=ih (fun i hi=>h i (by omega))
    rw [h n (by omega),fresh_card,sum_range_succ]
    omega

/-- The abstract budget ceiling applies directly to a deduplicating
fact ledger, not batch sizes that may contain copies. -/
theorem distinct_ledger_ceiling (L B : ℕ→Finset α) (V t : ℕ)
    (step:∀ i<t,L (i+1)=L i∪B i)
    (budget:∀ i<t,(B i\L i).card≤V) :
    (L t).card≤(L 0).card+t*V := by
  apply linear_cap (fun i=>(L i).card) V t
  intro i hi
  change (L (i+1)).card≤(L i).card+V
  rw [step i hi,fresh_card]
  exact Nat.add_le_add_left (budget i hi) _

end Distinct

/-- Dropping rate strictness permits a perpetual positive constant
ledger with zero fresh budget. -/
theorem equal_rate_control :
    ∃ K:ℕ→ℕ, 0<K 0 ∧ (∀ t,1*K t≤1*K (t+1)) ∧ (∀ t,K (t+1)≤K t+0) := by
  exact ⟨fun _=>1,by decide,by simp,by simp⟩

/-- Dropping a positive seed allows the identically empty ledger,
even with strict rate and zero budget. -/
theorem zero_seed_control :
    ∃ K:ℕ→ℕ, K 0=0 ∧ (∀ t,2*K t≤1*K (t+1)) ∧ (∀ t,K (t+1)≤K t+0) := by
  exact ⟨fun _=>0,rfl,by simp,by simp⟩

theorem reuse_control :
    freshCost 2 2 1<sharedCost 2 6 1 ∧
    freshCost 3 2 1=sharedCost 3 6 1 ∧
    sharedCost 4 6 1<freshCost 4 2 1 := by decide +kernel

/-- The naive sum of batch sizes overcounts a duplicate. -/
theorem duplicate_control :
    (({0}:Finset ℕ)∪{0}).card=1 ∧ ({0}:Finset ℕ).card+({0}:Finset ℕ).card=2 := by
  decide +kernel

#print axioms ratio_iterate
#print axioms linear_cap
#print axioms finite_horizon_ceiling
#print axioms ratio_strict_step
#print axioms strict_lower
#print axioms local_capacity
#print axioms finite_proportional_capacity
#print axioms no_perpetual_growth
#print axioms doubling_five_impossible
#print axioms doubling_four_attained
#print axioms reuse_break_even
#print axioms reuse_strict
#print axioms reuse_savings
#print axioms fresh_card
#print axioms fresh_iff_growth
#print axioms distinct_ledger_exact
#print axioms distinct_ledger_ceiling
#print axioms equal_rate_control
#print axioms zero_seed_control
#print axioms reuse_control
#print axioms duplicate_control
end VerifiedKnowledge
