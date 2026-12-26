/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VerificationLag
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite portfolio of maturation delays. Slots contributed by each
cohort are durable and additive; these are premises, not empirical claims. -/
namespace VerifiedKnowledge
open Finset
variable {ι : Type*}

def PortfolioSupply (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ) (k t : ℕ) : ℕ :=
  ∑ j ∈ S, β j * (K (t-d j)-k)

def PortfolioFeasible (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k V : ℕ) : Prop :=
  K 0 = k ∧ (∀ t, r*K t≤K (t+1)) ∧
    (∀ t, K (t+1)-K t≤V+PortfolioSupply S d β K k t)

def EarlyRate (S : Finset ι) (d β : ι → ℕ) (r t m : ℕ) : ℕ :=
  ∑ j ∈ S, if d j<t then β j*r^(m-d j) else 0

def MatureRate (S : Finset ι) (d β : ι → ℕ) (r t : ℕ) : ℕ :=
  ∑ j ∈ S, if d j≤t then β j*r^(t-d j) else 0

def SeedRate (S : Finset ι) (d β : ι → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ S, if d j<t then β j else 0

def GeometricSupply (S : Finset ι) (d β : ι → ℕ) (r k t : ℕ) : ℕ :=
  PortfolioSupply S d β (fun u=>r^u*k) k t

theorem geometric_growth (r k t : ℕ) : r*(r^t*k)=r^(t+1)*k := by
  rw [pow_succ]
  ac_rfl

theorem geometric_seed_le (r k t : ℕ) (hr : 1≤r) : k≤r^t*k := by
  have hm := lag_stock_monotone (fun u=>r^u*k) r hr
    (fun u => (geometric_growth r k u).le)
  simpa using hm (show 0≤t by omega)

/-- Every supplied slot is charged once against its actual mature stock,
retaining the seed deduction. Scaling uses any exponent covering all
strictly early delays, not necessarily the time t itself. -/
theorem portfolio_scaled_supply (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k t m : ℕ) (hr : 1≤r) (h0 : K 0=k)
    (hg : ∀ u, r*K u≤K (u+1))
    (hm : ∀ j∈S, d j<t → d j≤m) :
    r^m*PortfolioSupply S d β K k t + r^m*k*SeedRate S d β t
      ≤ EarlyRate S d β r t m*K t := by
  have hmono := lag_stock_monotone K r hr hg
  unfold PortfolioSupply SeedRate EarlyRate
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : d j<t
  · rw [ite_eq_left h, ite_eq_left h]
    have hk : k≤K (t-d j) := by
      rw [←h0]
      exact hmono (by omega)
    have hs := lag_shift_growth K r (t-d j) (d j) hg
    rw [show t-d j+d j=t by omega] at hs
    have hb := Nat.mul_le_mul_left (r^(m-d j)) hs
    have he : r^m*K (t-d j)=r^(m-d j)*(r^d j*K (t-d j)) := by
      rw [←Nat.mul_assoc, ←pow_add, show m-d j+d j=m from by have := hm j hj h; omega]
    rw [←he] at hb
    have hsub : K (t-d j)-k+k=K (t-d j) := by omega
    calc
      r^m*(β j*(K (t-d j)-k))+r^m*k*β j =
          β j*(r^m*(K (t-d j)-k+k)) := by ring
      _ = β j*(r^m*K (t-d j)) := by rw [hsub]
      _ ≤ β j*(r^(m-d j)*K t) := Nat.mul_le_mul_left _ hb
      _ = (β j*r^(m-d j))*K t := by ring
  · simp [h, show t-d j=0 by omega, h0]

/-- On the minimum-growth schedule the seed-deducted supply is exact. -/
theorem geometric_supply_seed (S : Finset ι) (d β : ι → ℕ) (r k t : ℕ)
    (hr : 1≤r) :
    GeometricSupply S d β r k t + k*SeedRate S d β t =
      k*EarlyRate S d β r t t := by
  unfold GeometricSupply PortfolioSupply SeedRate EarlyRate
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : d j<t
  · rw [ite_eq_left h, ite_eq_left h]
    have hk := geometric_seed_le r k (t-d j) hr
    change β j*(r^(t-d j)*k-k)+k*β j=k*(β j*r^(t-d j))
    calc
      β j*(r^(t-d j)*k-k)+k*β j =
          β j*(r^(t-d j)*k-k+k) := by ring
      _ = β j*(r^(t-d j)*k) := by rw [Nat.sub_add_cancel hk]
      _ = k*(β j*r^(t-d j)) := by ring
  · simp [h, show t-d j=0 by omega]

/-- Exact supply increment when the next cohort becomes visible. -/
theorem geometric_supply_succ (S : Finset ι) (d β : ι → ℕ) (r k t : ℕ)
    (hr : 1≤r) :
    GeometricSupply S d β r k (t+1) = GeometricSupply S d β r k t +
      (r-1)*k*MatureRate S d β r t := by
  unfold GeometricSupply PortfolioSupply MatureRate
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : d j≤t
  · rw [ite_eq_left h]
    rw [show t+1-d j=t-d j+1 by omega]
    have hk := geometric_seed_le r k (t-d j) hr
    have hstep := lag_geometric_step r k (t-d j) hr
    have hmono := (geometric_growth r k (t-d j)).symm
    have hle : r^(t-d j)*k ≤ r^(t-d j+1)*k := by
      rw [hmono]
      have hp := Nat.mul_le_mul_right (r^(t-d j)*k) hr
      simpa using hp
    have he : r^(t-d j+1)*k-k =
        (r^(t-d j)*k-k)+(r-1)*(r^(t-d j)*k) := by omega
    change β j*(r^(t-d j+1)*k-k) =
      β j*(r^(t-d j)*k-k)+(r-1)*k*(β j*r^(t-d j))
    rw [he]
    ring
  · simp [h, show t+1-d j=0 by omega, show t-d j=0 by omega]

theorem early_rate_succ (S : Finset ι) (d β : ι → ℕ) (r t : ℕ) :
    EarlyRate S d β r (t+1) (t+1)=r*MatureRate S d β r t := by
  unfold EarlyRate MatureRate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : d j≤t
  · rw [ite_eq_left (show d j<t+1 by omega), ite_eq_left h,
      show t+1-d j=t-d j+1 by omega, pow_succ]
    ring
  · simp [h, show ¬d j<t+1 by omega]

theorem mature_rate_succ_all (S : Finset ι) (d β : ι → ℕ) (r t : ℕ)
    (h : ∀ j∈S,d j≤t) :
    MatureRate S d β r (t+1)=r*MatureRate S d β r t := by
  rw [←early_rate_succ]
  unfold MatureRate EarlyRate
  apply Finset.sum_congr rfl
  intro j hj
  simp [show d j≤t+1 by have := h j hj; omega, show d j<t+1 by have := h j hj; omega]

/-- Actual local capacity after retaining the mature seed charge. -/
theorem portfolio_scaled_tax (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k V t m : ℕ) (hr : 1≤r) (h : PortfolioFeasible S d β K r k V)
    (hm : ∀ j∈S,d j<t → d j≤m) :
    LagTax r m*K t+r^m*k*SeedRate S d β t ≤
      r^m*V+EarlyRate S d β r t m*K t := by
  obtain ⟨h0,hg,hb⟩ := h
  have hmono := lag_stock_monotone K r hr hg
  have hn := hmono (show t≤t+1 by omega)
  have hb' := hb t
  have hc : K (t+1)≤K t+(V+PortfolioSupply S d β K k t) := by omega
  have hl := local_capacity (a:=r) (b:=1) hr (by simpa using hg t) hc
  rw [one_mul] at hl
  have hs := Nat.mul_le_mul_left (r^m) hl
  rw [Nat.mul_add] at hs
  have he : r^m*((r-1)*K t)=LagTax r m*K t := by unfold LagTax; ring
  rw [he] at hs
  have hp := portfolio_scaled_supply S d β K r k t m hr h0 hg hm
  omega

/-- If the strictly earlier cohorts have not yet crossed the growth
tariff, every feasible trajectory must pay at least the geometric
startup deficit at that time. -/
theorem geometric_budget_of_low_rate (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k V t : ℕ) (hr : 1≤r) (h : PortfolioFeasible S d β K r k V)
    (hRate : EarlyRate S d β r t t≤LagTax r t) :
    LagTax r t*k≤V+GeometricSupply S d β r k t := by
  have hp := portfolio_scaled_tax S d β K r k V t t hr h
    (fun j _ hj => hj.le)
  have hg := lag_shift_growth K r 0 t h.2.1
  rw [h.1, Nat.zero_add] at hg
  let A := EarlyRate S d β r t t
  let T := LagTax r t
  have hTA : T=(T-A)+A := by have hh : A≤T := hRate; omega
  have hsplit : T*K t=(T-A)*K t+A*K t := by rw [←Nat.add_mul, ←hTA]
  change T*K t+r^t*k*SeedRate S d β t ≤ r^t*V+A*K t at hp
  rw [hsplit] at hp
  have hcore : (T-A)*K t+r^t*k*SeedRate S d β t ≤ r^t*V := by omega
  have hmin := Nat.mul_le_mul_left (T-A) hg
  have hgeo := geometric_supply_seed S d β r k t hr
  change GeometricSupply S d β r k t+k*SeedRate S d β t=k*A at hgeo
  have hmul : r^t*(T*k) = (T-A)*(r^t*k)+r^t*(k*A) := by
    calc
      r^t*(T*k) = r^t*(((T-A)+A)*k) := by rw [←hTA]
      _ = _ := by ring
  have hseed : r^t*k*SeedRate S d β t=r^t*(k*SeedRate S d β t) := by ring
  rw [hseed] at hcore
  have hgeo'' : r^t*(k*A)=r^t*GeometricSupply S d β r k t+
      r^t*(k*SeedRate S d β t) := by rw [←hgeo, Nat.mul_add]
  change T*k≤V+GeometricSupply S d β r k t
  by_contra! hbad
  have hb := Nat.mul_lt_mul_of_pos_left hbad (pow_pos (by omega : 0<r) t)
  rw [Nat.mul_add, hmul, hgeo''] at hb
  omega

/-- Exact startup lower bounds for every time, even if the rate
has crossed the tariff: the geometric deficit never rises in that
case, so the earlier necessary bound transports. -/
theorem geometric_budget_necessary (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k V : ℕ) (hr : 1≤r) (h : PortfolioFeasible S d β K r k V) :
    ∀ t, LagTax r t*k≤V+GeometricSupply S d β r k t := by
  intro t
  induction t with
  | zero =>
    apply geometric_budget_of_low_rate S d β K r k V 0 hr h
    simp [EarlyRate]
  | succ t ih =>
    by_cases hlow : EarlyRate S d β r (t+1) (t+1)≤LagTax r (t+1)
    · exact geometric_budget_of_low_rate S d β K r k V _ hr h hlow
    · rw [early_rate_succ] at hlow
      have ht : LagTax r (t+1)=r*LagTax r t := by unfold LagTax; rw [pow_succ]; ring
      rw [ht] at hlow
      have hrate : LagTax r t≤MatureRate S d β r t := by
        by_contra! hb
        have hl := Nat.mul_le_mul_left r hb.le
        omega
      have hinc := Nat.mul_le_mul_left ((r-1)*k) hrate
      have ht' : LagTax r (t+1)*k=LagTax r t*k+(r-1)*k*LagTax r t := by
        rw [ht]
        have he : (r-1)+1=r := by omega
        calc
          r*LagTax r t*k = ((r-1)+1)*LagTax r t*k := by
            exact congrArg (fun x : ℕ => x*LagTax r t*k) he.symm
          _ = _ := by ring
      rw [ht', geometric_supply_succ S d β r k t hr]
      omega

/-- Mature supply must cover the complete tariff, independently of
the starting baseline. -/
theorem portfolio_rate_necessary (S : Finset ι) (d β : ι → ℕ) (K : ℕ → ℕ)
    (r k V D : ℕ) (hr : 2≤r) (hk : 0<k) (hD : ∀ j∈S,d j≤D)
    (h : PortfolioFeasible S d β K r k V) :
    LagTax r D≤MatureRate S d β r D := by
  by_contra! hbad
  let t := D+r^D*V+1
  have hl := strict_lower K r 1 (by omega) (by rw [h.1]; exact hk)
    t (fun i _ => by simpa using h.2.1 i)
  have hp := portfolio_scaled_tax S d β K r k V t D (by omega) h
    (fun j hj _ => hD j hj)
  have he : EarlyRate S d β r t D=MatureRate S d β r D := by
    unfold EarlyRate MatureRate
    apply Finset.sum_congr rfl
    intro j hj
    have hd := hD j hj
    simp [hd, show d j<t by unfold t; omega]
  rw [he] at hp
  have hi := Nat.mul_le_mul_right (K t) (show MatureRate S d β r D+1≤LagTax r D by omega)
  rw [Nat.add_mul, one_mul] at hi
  have ht : r^D*V<t := by dsimp [t]; omega
  omega

/-- Finite startup certificate plus mature coverage suffices;
the exact geometric schedule is a witness. -/
theorem portfolio_geometric_suffices (S : Finset ι) (d β : ι → ℕ)
    (r k V D : ℕ) (hr : 1≤r) (hD : ∀ j∈S,d j≤D)
    (hRate : LagTax r D≤MatureRate S d β r D)
    (hStart : ∀ t≤D,LagTax r t*k≤V+GeometricSupply S d β r k t) :
    PortfolioFeasible S d β (fun t=>r^t*k) r k V := by
  have ha : ∀ u, LagTax r (D+u)≤MatureRate S d β r (D+u) ∧
      LagTax r (D+u)*k≤V+GeometricSupply S d β r k (D+u) := by
    intro u
    induction u with
    | zero => simpa using And.intro hRate (hStart D le_rfl)
    | succ u ih =>
      rw [Nat.add_succ]
      have hR := mature_rate_succ_all S d β r (D+u)
        (fun j hj => (hD j hj).trans (by omega))
      have ht : LagTax r (D+u+1)=r*LagTax r (D+u) := by
        unfold LagTax
        rw [pow_succ]
        ring
      constructor
      · rw [hR, ht]
        exact Nat.mul_le_mul_left _ ih.1
      · have hinc := Nat.mul_le_mul_left ((r-1)*k) ih.1
        have ht' : LagTax r (D+u+1)*k=LagTax r (D+u)*k+
            (r-1)*k*LagTax r (D+u) := by
          rw [ht]
          have he : (r-1)+1=r := by omega
          calc
            r*LagTax r (D+u)*k = ((r-1)+1)*LagTax r (D+u)*k := by
              exact congrArg (fun x : ℕ => x*LagTax r (D+u)*k) he.symm
            _ = _ := by ring
        rw [ht', geometric_supply_succ S d β r k (D+u) hr]
        omega
  refine ⟨by simp, fun t => (geometric_growth r k t).le, ?_⟩
  intro t
  change r^(t+1)*k-r^t*k≤V+GeometricSupply S d β r k t
  rw [lag_geometric_step r k t hr, ←Nat.mul_assoc]
  change LagTax r t*k≤V+GeometricSupply S d β r k t
  by_cases ht : t≤D
  · exact hStart t ht
  · have he := (ha (t-D)).2
    rw [show D+(t-D)=t by omega] at he
    exact he

/-- Exact perpetual classification, including the minimal baseline
reserve via the finite startup inequalities. No optimization over
arbitrary trajectories remains. -/
theorem portfolio_feasible_iff (S : Finset ι) (d β : ι → ℕ)
    (r k V D : ℕ) (hr : 2≤r) (hk : 0<k) (hD : ∀ j∈S,d j≤D) :
    (∃ K,PortfolioFeasible S d β K r k V) ↔
      LagTax r D≤MatureRate S d β r D ∧
      (∀ t≤D,LagTax r t*k≤V+GeometricSupply S d β r k t) := by
  constructor
  · rintro ⟨K,h⟩
    exact ⟨portfolio_rate_necessary S d β K r k V D hr hk hD h,
      fun t _=>geometric_budget_necessary S d β K r k V (by omega) h t⟩
  · rintro ⟨hR,hS⟩
    exact ⟨_, portfolio_geometric_suffices S d β r k V D (by omega) hD hR hS⟩


/-- The singleton portfolio agrees exactly with the previous lag model. -/
theorem singleton_portfolio (r d k V β : ℕ) (hr : 2≤r) (hk : 0<k) :
    (∃ K,PortfolioFeasible ({()} : Finset Unit) (fun _=>d) (fun _=>β) K r k V) ↔
      LagTax r d*k≤V ∧ LagTax r d≤β := by
  simpa [PortfolioFeasible,PortfolioSupply,LagFeasible] using
    lag_feasible_iff r d k V β hr hk

/-- Two genuine cohorts: one slot after delay one and four slots after
delay three together meet the doubling tariff eight. The minimum
startup reserve is only 5k, rather than the single-delay 8k. -/
theorem mixed_delay_exact (k V : ℕ) (hk : 0<k) :
    (∃ K,PortfolioFeasible (Finset.univ : Finset Bool)
      (fun b=>if b then 3 else 1) (fun b=>if b then 4 else 1) K 2 k V) ↔ 5*k≤V := by
  rw [portfolio_feasible_iff _ _ _ _ _ _ 3 (by decide) hk (by decide)]
  have hBool : (Finset.univ : Finset Bool)={false,true} := by decide
  rw [hBool]
  constructor
  · intro h
    have hl := h.2 3 (by decide)
    simp [LagTax, GeometricSupply, PortfolioSupply, Finset.sum_insert] at hl
    omega
  · intro h
    constructor
    · decide
    · intro t ht
      have ht' : t=0∨t=1∨t=2∨t=3 := by omega
      rcases ht' with rfl|rfl|rfl|rfl <;>
        simp [LagTax, GeometricSupply, PortfolioSupply, Finset.sum_insert] <;> omega

theorem mixed_delay_one_short_impossible (k V : ℕ) (hk : 0<k) :
    ¬∃ K,PortfolioFeasible (Finset.univ : Finset Bool)
      (fun b=>if b then 3 else 1) (fun b=>if b then 3 else 1) K 2 k V := by
  rintro ⟨K,h⟩
  have hg := portfolio_rate_necessary _ _ _ K 2 k V 3 (by decide) hk (by decide) h
  have hn : ¬LagTax 2 3≤MatureRate (Finset.univ : Finset Bool)
      (fun b=>if b then 3 else 1) (fun b=>if b then 3 else 1) 2 3 := by decide
  exact hn hg

#print axioms geometric_growth
#print axioms geometric_seed_le
#print axioms portfolio_scaled_supply
#print axioms geometric_supply_seed
#print axioms geometric_supply_succ
#print axioms early_rate_succ
#print axioms mature_rate_succ_all
#print axioms portfolio_scaled_tax
#print axioms geometric_budget_of_low_rate
#print axioms geometric_budget_necessary
#print axioms portfolio_rate_necessary
#print axioms portfolio_geometric_suffices
#print axioms portfolio_feasible_iff
#print axioms singleton_portfolio
#print axioms mixed_delay_exact
#print axioms mixed_delay_one_short_impossible
end VerifiedKnowledge
