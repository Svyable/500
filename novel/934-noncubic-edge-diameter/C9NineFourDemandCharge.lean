/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
open C9Loss4

abbrev Clause := List Edge × Nat
abbrev Demand := (Edge × Edge) × Nat

def edgeHits (c : Clause) (e : Edge) : Nat :=
  if c.1.contains e then c.2 else 0

def charge (cs : List Clause) (e : Edge) : Nat :=
  (cs.map fun c=>edgeHits c e).sum

def mass (cs : List Clause) : Nat := (cs.map Prod.snd).sum

def clauseMet (pp : List Edge) (c : Clause) : Bool :=
  pp.any fun e=>c.1.contains e

private theorem sum_map_add' {α : Type} (xs : List α) (a b : α→Nat) :
    (xs.map (fun x=>a x+b x)).sum=(xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_map_le' {α : Type} (xs : List α) (a b : α→Nat)
    (h : ∀ x∈xs,a x≤b x) : (xs.map a).sum≤(xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))

theorem charge_transpose (cs : List Clause) (pp : List Edge) :
    (pp.map (charge cs)).sum =
      (cs.map fun c=>(pp.map (edgeHits c)).sum).sum := by
  induction pp with
  | nil =>
    change 0 = (cs.map (fun _ => 0)).sum
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.zero_add]
      exact ih
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih,charge]
    rw [sum_map_add']

theorem met_le_hits (pp : List Edge) (c : Clause)
    (h : clauseMet pp c=true) : c.2≤(pp.map (edgeHits c)).sum := by
  induction pp with
  | nil => simp [clauseMet] at h
  | cons e es ih =>
    by_cases he : e ∈ c.1
    · simp [edgeHits,he]
    · have h' : clauseMet es c=true := by simpa [clauseMet,List.any,he] using h
      simpa [edgeHits,he] using ih h'

theorem ppCost_sum (d : Data) (pp : List Edge) :
    ppCost d pp=(pp.map (edgeCost d)).sum := by
  induction pp with
  | nil => rfl
  | cons e es ih => simp [ppCost_cons,ih]

theorem mass_le_ppCost (d : Data) (pp allowed : List Edge) (cs : List Clause)
    (hsub : List.Sublist pp allowed)
    (hmet : cs.all (clauseMet pp)=true)
    (hcharge : allowed.all (fun e=>decide (charge cs e≤edgeCost d e))=true) :
    mass cs≤ppCost d pp := by
  have hm : ∀ c∈cs, clauseMet pp c=true := by
    simpa only [List.all_eq_true] using hmet
  have hc : ∀ e∈allowed,charge cs e≤edgeCost d e := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hcharge
  have h₁ : mass cs≤(cs.map fun c=>(pp.map (edgeHits c)).sum).sum :=
    sum_map_le' cs Prod.snd _ (fun c h=>met_le_hits pp c (hm c h))
  have h₂ : (pp.map (charge cs)).sum≤(pp.map (edgeCost d)).sum :=
    sum_map_le' pp _ _ (fun e h=>hc e (hsub.subset h))
  rw [←charge_transpose] at h₁
  rw [ppCost_sum]
  exact Nat.le_trans h₁ h₂

def parentTouches (f : Frame) (u : Nat) (a : Edge) : Bool :=
  ((parents f).getD u []).any fun v=>9+v==a.1 || 9+v==a.2

def crossesDemand (f : Frame) (a b e : Edge) : Bool :=
  (parentTouches f e.1 a && parentTouches f e.2 b) ||
  (parentTouches f e.2 a && parentTouches f e.1 b)

def demandClause (f : Frame) (d : Data) (r : Demand) : Clause :=
  ((ppAllowed f d).filter (crossesDemand f r.1.1 r.1.2),r.2)

def demandClauses (f : Frame) (rs : List Demand) : List Clause :=
  rs.map (demandClause f (data f))

def coreFar (g : Graph) (a b : Edge) : Bool :=
  !near g a.1 b.1 3 && !near g a.1 b.2 3 &&
  !near g a.2 b.1 3 && !near g a.2 b.2 3

def demandValid (f : Frame) (r : Demand) : Bool :=
  (baseEdges f).contains r.1.1 && (baseEdges f).contains r.1.2 &&
  coreFar (data f).g r.1.1 r.1.2

def demandChargeOK (f : Frame) (rs : List Demand) : Bool :=
  let d := data f
  let cs := demandClauses f rs
  (ppAllowed f d).all (fun e=>decide (charge cs e≤edgeCost d e))

theorem no_demand_budget (f : Frame) (rs : List Demand) (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f (data f)))
    (hmet : (demandClauses f rs).all (clauseMet pp)=true)
    (hcharge : demandChargeOK f rs=true)
    (hlarge : budget f < mass (demandClauses f rs))
    (hbudget : ppCost (data f) pp≤budget f) : False := by
  have hh := mass_le_ppCost (data f) pp (ppAllowed f (data f))
    (demandClauses f rs) hsub hmet hcharge
  omega

def requests21 : List Demand := [(((2,11),(14,17)),4),(((3,12),(7,16)),2),(((6,15),(9,12)),2),(((7,16),(10,13)),2)]
theorem requests21_valid : requests21.all (demandValid f21)=true := by decide +kernel
theorem requests21_charge : demandChargeOK f21 requests21=true := by decide +kernel
theorem requests21_large : budget f21<mass (demandClauses f21 requests21) := by decide +kernel
theorem demand_excludes21 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f21 (data f21)))
    (hmet : (demandClauses f21 requests21).all (clauseMet pp)=true)
    (hbudget : ppCost (data f21) pp≤budget f21) : False :=
  no_demand_budget f21 requests21 pp hsub hmet requests21_charge requests21_large hbudget

def requests53 : List Demand := [(((0,9),(5,14)),2),(((1,10),(13,16)),2),(((2,11),(7,16)),2),(((6,15),(9,12)),2),(((8,17),(11,14)),2)]
theorem requests53_valid : requests53.all (demandValid f53)=true := by decide +kernel
theorem requests53_charge : demandChargeOK f53 requests53=true := by decide +kernel
theorem requests53_large : budget f53<mass (demandClauses f53 requests53) := by decide +kernel
theorem demand_excludes53 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f53 (data f53)))
    (hmet : (demandClauses f53 requests53).all (clauseMet pp)=true)
    (hbudget : ppCost (data f53) pp≤budget f53) : False :=
  no_demand_budget f53 requests53 pp hsub hmet requests53_charge requests53_large hbudget

def requests56 : List Demand := [(((0,9),(5,14)),2),(((1,10),(13,16)),2),(((2,11),(7,16)),2),(((6,15),(9,12)),2),(((8,17),(11,14)),2)]
theorem requests56_valid : requests56.all (demandValid f56)=true := by decide +kernel
theorem requests56_charge : demandChargeOK f56 requests56=true := by decide +kernel
theorem requests56_large : budget f56<mass (demandClauses f56 requests56) := by decide +kernel
theorem demand_excludes56 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f56 (data f56)))
    (hmet : (demandClauses f56 requests56).all (clauseMet pp)=true)
    (hbudget : ppCost (data f56) pp≤budget f56) : False :=
  no_demand_budget f56 requests56 pp hsub hmet requests56_charge requests56_large hbudget

def requests59 : List Demand := [(((0,9),(5,14)),2),(((3,12),(7,16)),2),(((6,15),(9,12)),2),(((8,17),(11,14)),2),(((10,15),(13,17)),2)]
theorem requests59_valid : requests59.all (demandValid f59)=true := by decide +kernel
theorem requests59_charge : demandChargeOK f59 requests59=true := by decide +kernel
theorem requests59_large : budget f59<mass (demandClauses f59 requests59) := by decide +kernel
theorem demand_excludes59 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f59 (data f59)))
    (hmet : (demandClauses f59 requests59).all (clauseMet pp)=true)
    (hbudget : ppCost (data f59) pp≤budget f59) : False :=
  no_demand_budget f59 requests59 pp hsub hmet requests59_charge requests59_large hbudget

def requests62 : List Demand := [(((0,9),(5,14)),2),(((2,11),(7,16)),2),(((6,15),(9,12)),2),(((8,17),(11,14)),2),(((10,15),(13,17)),2)]
theorem requests62_valid : requests62.all (demandValid f62)=true := by decide +kernel
theorem requests62_charge : demandChargeOK f62 requests62=true := by decide +kernel
theorem requests62_large : budget f62<mass (demandClauses f62 requests62) := by decide +kernel
theorem demand_excludes62 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f62 (data f62)))
    (hmet : (demandClauses f62 requests62).all (clauseMet pp)=true)
    (hbudget : ppCost (data f62) pp≤budget f62) : False :=
  no_demand_budget f62 requests62 pp hsub hmet requests62_charge requests62_large hbudget

#print axioms charge_transpose
#print axioms met_le_hits
#print axioms ppCost_sum
#print axioms mass_le_ppCost
#print axioms no_demand_budget
#print axioms requests21_valid
#print axioms requests21_charge
#print axioms requests21_large
#print axioms demand_excludes21
#print axioms requests53_valid
#print axioms requests53_charge
#print axioms requests53_large
#print axioms demand_excludes53
#print axioms requests56_valid
#print axioms requests56_charge
#print axioms requests56_large
#print axioms demand_excludes56
#print axioms requests59_valid
#print axioms requests59_charge
#print axioms requests59_large
#print axioms demand_excludes59
#print axioms requests62_valid
#print axioms requests62_charge
#print axioms requests62_large
#print axioms demand_excludes62
end C9NineFour
