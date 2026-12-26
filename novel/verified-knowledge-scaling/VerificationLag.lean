/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerifiedKnowledge

/-! Exact arithmetic capacity of a delayed distinct-fact ledger.
The capacity rule models durable reusable verification slots; it does
not assert that real systems generate such slots or attain these rates. -/
namespace VerifiedKnowledge

/-- After delay d, each post-seed verified fact contributes β durable
verification slots per subsequent step. V is the baseline slot count. -/
def LagFeasible (K : ℕ → ℕ) (r d k V β : ℕ) : Prop :=
  K 0 = k ∧
  (∀ t, r * K t ≤ K (t+1)) ∧
  (∀ t, K (t+1) - K t ≤ V + β * (K (t-d) - k))

def LagTax (r d : ℕ) : ℕ := (r-1)*r^d

theorem lag_shift_growth (K : ℕ → ℕ) (r s d : ℕ)
    (h : ∀ t, r*K t ≤ K (t+1)) :
    r^d*K s ≤ K (s+d) := by
  have hp := ratio_iterate (fun t => K (s+t)) r 1 d
    (fun i _ => by simpa [Nat.add_assoc] using h (s+i))
  simpa using hp

theorem lag_stock_monotone (K : ℕ → ℕ) (r : ℕ) (hr : 1≤r)
    (h : ∀ t, r*K t ≤ K (t+1)) : Monotone K := by
  apply monotone_nat_of_le_succ
  intro t
  have hl := Nat.mul_le_mul_right (K t) hr
  rw [one_mul] at hl
  exact hl.trans (h t)

/-- Every delayed stock pays the full geometric amplification tax. -/
theorem lag_local_tax {K : ℕ → ℕ} {r d k V β : ℕ} (hr : 1≤r)
    (h : LagFeasible K r d k V β) (s : ℕ) :
    LagTax r d * K s ≤ V + β * (K s-k) := by
  obtain ⟨_,hg,hb⟩ := h
  have hm := lag_stock_monotone K r hr hg
  have hp := lag_shift_growth K r s d hg
  have hb' := hb (s+d)
  rw [show s+d-d=s by omega] at hb'
  have hmon := hm (show s+d≤s+d+1 by omega)
  have hb'' : K (s+d+1) ≤ K (s+d) + (V+β*(K s-k)) := by omega
  have hc := local_capacity (a:=r) (b:=1) hr
    (by simpa using hg (s+d)) hb''
  rw [one_mul] at hc
  unfold LagTax
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hp).trans hc

/-- The last startup transition (t=d) is fully paid from V. -/
theorem lag_startup_necessary {K : ℕ → ℕ} {r d k V β : ℕ} (hr : 1≤r)
    (h : LagFeasible K r d k V β) : LagTax r d * k ≤ V := by
  have hc := lag_local_tax hr h 0
  rw [h.1, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hc
  exact hc

/-- A positive seed makes any inadequate mature-slot rate impossible
even if the baseline capacity is arbitrarily large. -/
theorem lag_rate_necessary {K : ℕ → ℕ} {r d k V β : ℕ} (hr : 2≤r)
    (hk : 0<k) (h : LagFeasible K r d k V β) : LagTax r d ≤ β := by
  by_contra! hbad
  have hl := strict_lower K r 1 (by omega) (by rw [h.1]; exact hk)
    (V+1) (fun i _ => by simpa using h.2.1 i)
  have hc := lag_local_tax (by omega : 1≤r) h (V+1)
  have ht := Nat.mul_le_mul_right (K (V+1)) (show β+1≤LagTax r d by omega)
  rw [Nat.add_mul, one_mul] at ht
  have hs := Nat.mul_le_mul_left β (Nat.sub_le (K (V+1)) k)
  omega

theorem lag_geometric_step (r k t : ℕ) (hr : 1≤r) :
    r^(t+1)*k-r^t*k = (r-1)*(r^t*k) := by
  have he : (r-1)+1=r := by omega
  have he' : (r-1)*(r^t*k)+r^t*k = r*(r^t*k) := by
    have hh := congrArg (fun a : ℕ => a*(r^t*k)) he
    rw [Nat.add_mul, one_mul] at hh
    exact hh
  rw [pow_succ]
  have ha : r^t*r*k = r*(r^t*k) := by ac_rfl
  rw [ha]
  omega

/-- The exact geometric schedule attains both necessary thresholds. -/
theorem lag_geometric_attains (r d k V β : ℕ) (hr : 1≤r)
    (hV : LagTax r d*k≤V) (hβ : LagTax r d≤β) :
    LagFeasible (fun t => r^t*k) r d k V β := by
  have hg : ∀ t, r*(r^t*k) ≤ r^(t+1)*k := by
    intro t
    rw [pow_succ]
    exact le_of_eq (by ac_rfl)
  refine ⟨by simp, hg, ?_⟩
  intro t
  rw [lag_geometric_step r k t hr]
  by_cases ht : t<d
  · have hm := lag_stock_monotone (fun t=>r^t*k) r hr hg
    have hle := Nat.mul_le_mul_left (r-1) (hm ht.le)
    have hs : (r-1)*(r^d*k) = LagTax r d*k := by
      unfold LagTax
      rw [Nat.mul_assoc]
    rw [hs] at hle
    exact (hle.trans hV).trans (by omega)
  · have htd : t-d+d=t := by omega
    have he : r^t*k = r^d*(r^(t-d)*k) := by
      conv_lhs => rw [←htd, pow_add]
      ac_rfl
    rw [he, ←Nat.mul_assoc]
    change LagTax r d * (r^(t-d)*k) ≤ V + β*(r^(t-d)*k-k)
    have hm := lag_stock_monotone (fun t=>r^t*k) r hr hg
    have hseed : k≤r^(t-d)*k := by
      simpa using hm (show 0≤t-d by omega)
    have he' : (r^(t-d)*k-k)+k = r^(t-d)*k := by omega
    have hsplit : LagTax r d * (r^(t-d)*k) =
        LagTax r d*k+LagTax r d*(r^(t-d)*k-k) := by
      conv_lhs => rw [←he', Nat.mul_add]
      omega
    rw [hsplit]
    exact Nat.add_le_add hV (Nat.mul_le_mul_right _ hβ)

/-- Sharp perpetual feasibility: both startup and mature capacity
thresholds are attained simultaneously, without an asymptotic step. -/
theorem lag_feasible_iff (r d k V β : ℕ) (hr : 2≤r) (hk : 0<k) :
    (∃ K, LagFeasible K r d k V β) ↔ LagTax r d*k≤V ∧ LagTax r d≤β := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨lag_startup_necessary (by omega) h, lag_rate_necessary hr hk h⟩
  · rintro ⟨hV,hβ⟩
    exact ⟨_, lag_geometric_attains r d k V β (by omega) hV hβ⟩

theorem doubling_delay_three (k V β : ℕ) (hk : 0<k) :
    (∃ K, LagFeasible K 2 3 k V β) ↔ 8*k≤V ∧ 8≤β := by
  simpa [LagTax] using lag_feasible_iff 2 3 k V β (by decide) hk

theorem doubling_delay_three_seven_impossible (k V : ℕ) (hk : 0<k) :
    ¬ ∃ K, LagFeasible K 2 3 k V 7 := by
  intro h
  have hp := (doubling_delay_three k V 7 hk).mp h
  omega

theorem zero_delay (r k V β : ℕ) (hr : 2≤r) (hk : 0<k) :
    (∃ K, LagFeasible K r 0 k V β) ↔ (r-1)*k≤V ∧ r-1≤β := by
  simpa [LagTax] using lag_feasible_iff r 0 k V β hr hk

theorem lag_zero_seed_control (r d : ℕ) : LagFeasible (fun _=>0) r d 0 0 0 := by
  simp [LagFeasible]

#print axioms lag_shift_growth
#print axioms lag_stock_monotone
#print axioms lag_local_tax
#print axioms lag_startup_necessary
#print axioms lag_rate_necessary
#print axioms lag_geometric_step
#print axioms lag_geometric_attains
#print axioms lag_feasible_iff
#print axioms doubling_delay_three
#print axioms doubling_delay_three_seven_impossible
#print axioms zero_delay
#print axioms lag_zero_seed_control
end VerifiedKnowledge
