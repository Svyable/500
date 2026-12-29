/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9EightTwoModel
public import C9NineFourDemandCharge
@[expose] public section
namespace C9EightTwo
open C9Loss4
open C9NineFour (Clause Demand edgeHits charge mass clauseMet mass_le_ppCost)

def parentTouches (f : Frame) (u : Nat) (a : Edge) : Bool :=
  ((parents f).getD u []).any fun v=>spoke v==a.1 || spoke v==a.2

def crossesDemand (f : Frame) (a b e : Edge) : Bool :=
  (parentTouches f e.1 a && parentTouches f e.2 b) ||
  (parentTouches f e.2 a && parentTouches f e.1 b)

def demandClause (f : Frame) (d : Data) (r : Demand) : Clause :=
  ((ppAllowed f d).filter (crossesDemand f r.1.1 r.1.2),r.2)

def demandClauses (f : Frame) (rs : List Demand) : List Clause :=
  rs.map (demandClause f (data f))

def demandValid (f : Frame) (r : Demand) : Bool :=
  (baseEdges f).contains r.1.1 && (baseEdges f).contains r.1.2 &&
  C9NineFour.coreFar (data f).g r.1.1 r.1.2

def demandChargeOK (f : Frame) (rs : List Demand) : Bool :=
  let d := data f
  let cs := demandClauses f rs
  (ppAllowed f d).all (fun e=>decide (charge cs e≤C9NineFour.edgeCost d e))

theorem no_demand_budget (f : Frame) (rs : List Demand) (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f (data f)))
    (hmet : (demandClauses f rs).all (clauseMet pp)=true)
    (hcharge : demandChargeOK f rs=true)
    (hlarge : budget f < mass (demandClauses f rs))
    (hbudget : ppCost (data f) pp≤budget f) : False := by
  have hh := mass_le_ppCost (data f) pp (ppAllowed f (data f))
    (demandClauses f rs) hsub hmet hcharge
  omega

def requests12 : List Demand := [(((2,11),(6,14)),2),(((10,13),(12,15)),2)]
theorem requests12_valid : requests12.all (demandValid f12)=true := by decide +kernel
theorem requests12_charge : demandChargeOK f12 requests12=true := by decide +kernel
theorem requests12_large : budget f12<mass (demandClauses f12 requests12) := by decide +kernel
theorem demand_excludes12 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f12 (data f12)))
    (hmet : (demandClauses f12 requests12).all (clauseMet pp)=true)
    (hbudget : ppCost (data f12) pp≤budget f12) : False :=
  no_demand_budget f12 requests12 pp hsub hmet requests12_charge requests12_large hbudget

def requests18 : List Demand := [(((2,11),(7,15)),4)]
theorem requests18_valid : requests18.all (demandValid f18)=true := by decide +kernel
theorem requests18_charge : demandChargeOK f18 requests18=true := by decide +kernel
theorem requests18_large : budget f18<mass (demandClauses f18 requests18) := by decide +kernel
theorem demand_excludes18 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f18 (data f18)))
    (hmet : (demandClauses f18 requests18).all (clauseMet pp)=true)
    (hbudget : ppCost (data f18) pp≤budget f18) : False :=
  no_demand_budget f18 requests18 pp hsub hmet requests18_charge requests18_large hbudget

def requests19 : List Demand := [(((3,12),(8,16)),2),(((8,16),(11,13)),2)]
theorem requests19_valid : requests19.all (demandValid f19)=true := by decide +kernel
theorem requests19_charge : demandChargeOK f19 requests19=true := by decide +kernel
theorem requests19_large : budget f19<mass (demandClauses f19 requests19) := by decide +kernel
theorem demand_excludes19 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f19 (data f19)))
    (hmet : (demandClauses f19 requests19).all (clauseMet pp)=true)
    (hbudget : ppCost (data f19) pp≤budget f19) : False :=
  no_demand_budget f19 requests19 pp hsub hmet requests19_charge requests19_large hbudget

def requests20 : List Demand := [(((3,12),(7,15)),2),(((8,16),(11,13)),2)]
theorem requests20_valid : requests20.all (demandValid f20)=true := by decide +kernel
theorem requests20_charge : demandChargeOK f20 requests20=true := by decide +kernel
theorem requests20_large : budget f20<mass (demandClauses f20 requests20) := by decide +kernel
theorem demand_excludes20 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f20 (data f20)))
    (hmet : (demandClauses f20 requests20).all (clauseMet pp)=true)
    (hbudget : ppCost (data f20) pp≤budget f20) : False :=
  no_demand_budget f20 requests20 pp hsub hmet requests20_charge requests20_large hbudget

def requests21 : List Demand := [(((2,11),(7,15)),4)]
theorem requests21_valid : requests21.all (demandValid f21)=true := by decide +kernel
theorem requests21_charge : demandChargeOK f21 requests21=true := by decide +kernel
theorem requests21_large : budget f21<mass (demandClauses f21 requests21) := by decide +kernel
theorem demand_excludes21 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f21 (data f21)))
    (hmet : (demandClauses f21 requests21).all (clauseMet pp)=true)
    (hbudget : ppCost (data f21) pp≤budget f21) : False :=
  no_demand_budget f21 requests21 pp hsub hmet requests21_charge requests21_large hbudget

def requests23 : List Demand := [(((2,11),(7,15)),2),(((3,12),(8,16)),2),(((8,16),(11,13)),2)]
theorem requests23_valid : requests23.all (demandValid f23)=true := by decide +kernel
theorem requests23_charge : demandChargeOK f23 requests23=true := by decide +kernel
theorem requests23_large : budget f23<mass (demandClauses f23 requests23) := by decide +kernel
theorem demand_excludes23 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f23 (data f23)))
    (hmet : (demandClauses f23 requests23).all (clauseMet pp)=true)
    (hbudget : ppCost (data f23) pp≤budget f23) : False :=
  no_demand_budget f23 requests23 pp hsub hmet requests23_charge requests23_large hbudget

def requests43 : List Demand := [(((2,11),(7,15)),2),(((10,14),(12,16)),2)]
theorem requests43_valid : requests43.all (demandValid f43)=true := by decide +kernel
theorem requests43_charge : demandChargeOK f43 requests43=true := by decide +kernel
theorem requests43_large : budget f43<mass (demandClauses f43 requests43) := by decide +kernel
theorem demand_excludes43 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f43 (data f43)))
    (hmet : (demandClauses f43 requests43).all (clauseMet pp)=true)
    (hbudget : ppCost (data f43) pp≤budget f43) : False :=
  no_demand_budget f43 requests43 pp hsub hmet requests43_charge requests43_large hbudget

def requests47 : List Demand := [(((2,11),(7,15)),2),(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests47_valid : requests47.all (demandValid f47)=true := by decide +kernel
theorem requests47_charge : demandChargeOK f47 requests47=true := by decide +kernel
theorem requests47_large : budget f47<mass (demandClauses f47 requests47) := by decide +kernel
theorem demand_excludes47 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f47 (data f47)))
    (hmet : (demandClauses f47 requests47).all (clauseMet pp)=true)
    (hbudget : ppCost (data f47) pp≤budget f47) : False :=
  no_demand_budget f47 requests47 pp hsub hmet requests47_charge requests47_large hbudget

def requests48 : List Demand := [(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests48_valid : requests48.all (demandValid f48)=true := by decide +kernel
theorem requests48_charge : demandChargeOK f48 requests48=true := by decide +kernel
theorem requests48_large : budget f48<mass (demandClauses f48 requests48) := by decide +kernel
theorem demand_excludes48 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f48 (data f48)))
    (hmet : (demandClauses f48 requests48).all (clauseMet pp)=true)
    (hbudget : ppCost (data f48) pp≤budget f48) : False :=
  no_demand_budget f48 requests48 pp hsub hmet requests48_charge requests48_large hbudget

def requests49 : List Demand := [(((3,12),(7,15)),2),(((8,16),(11,13)),2)]
theorem requests49_valid : requests49.all (demandValid f49)=true := by decide +kernel
theorem requests49_charge : demandChargeOK f49 requests49=true := by decide +kernel
theorem requests49_large : budget f49<mass (demandClauses f49 requests49) := by decide +kernel
theorem demand_excludes49 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f49 (data f49)))
    (hmet : (demandClauses f49 requests49).all (clauseMet pp)=true)
    (hbudget : ppCost (data f49) pp≤budget f49) : False :=
  no_demand_budget f49 requests49 pp hsub hmet requests49_charge requests49_large hbudget

def requests50 : List Demand := [(((1,10),(5,13)),2),(((3,12),(7,15)),2)]
theorem requests50_valid : requests50.all (demandValid f50)=true := by decide +kernel
theorem requests50_charge : demandChargeOK f50 requests50=true := by decide +kernel
theorem requests50_large : budget f50<mass (demandClauses f50 requests50) := by decide +kernel
theorem demand_excludes50 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f50 (data f50)))
    (hmet : (demandClauses f50 requests50).all (clauseMet pp)=true)
    (hbudget : ppCost (data f50) pp≤budget f50) : False :=
  no_demand_budget f50 requests50 pp hsub hmet requests50_charge requests50_large hbudget

def requests53 : List Demand := [(((1,10),(5,13)),2),(((3,12),(8,16)),2)]
theorem requests53_valid : requests53.all (demandValid f53)=true := by decide +kernel
theorem requests53_charge : demandChargeOK f53 requests53=true := by decide +kernel
theorem requests53_large : budget f53<mass (demandClauses f53 requests53) := by decide +kernel
theorem demand_excludes53 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f53 (data f53)))
    (hmet : (demandClauses f53 requests53).all (clauseMet pp)=true)
    (hbudget : ppCost (data f53) pp≤budget f53) : False :=
  no_demand_budget f53 requests53 pp hsub hmet requests53_charge requests53_large hbudget

def requests55 : List Demand := [(((3,12),(7,15)),4)]
theorem requests55_valid : requests55.all (demandValid f55)=true := by decide +kernel
theorem requests55_charge : demandChargeOK f55 requests55=true := by decide +kernel
theorem requests55_large : budget f55<mass (demandClauses f55 requests55) := by decide +kernel
theorem demand_excludes55 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f55 (data f55)))
    (hmet : (demandClauses f55 requests55).all (clauseMet pp)=true)
    (hbudget : ppCost (data f55) pp≤budget f55) : False :=
  no_demand_budget f55 requests55 pp hsub hmet requests55_charge requests55_large hbudget

def requests58 : List Demand := [(((1,10),(5,13)),2),(((3,12),(8,16)),2)]
theorem requests58_valid : requests58.all (demandValid f58)=true := by decide +kernel
theorem requests58_charge : demandChargeOK f58 requests58=true := by decide +kernel
theorem requests58_large : budget f58<mass (demandClauses f58 requests58) := by decide +kernel
theorem demand_excludes58 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f58 (data f58)))
    (hmet : (demandClauses f58 requests58).all (clauseMet pp)=true)
    (hbudget : ppCost (data f58) pp≤budget f58) : False :=
  no_demand_budget f58 requests58 pp hsub hmet requests58_charge requests58_large hbudget

def requests61 : List Demand := [(((1,10),(5,13)),2),(((3,12),(8,16)),2)]
theorem requests61_valid : requests61.all (demandValid f61)=true := by decide +kernel
theorem requests61_charge : demandChargeOK f61 requests61=true := by decide +kernel
theorem requests61_large : budget f61<mass (demandClauses f61 requests61) := by decide +kernel
theorem demand_excludes61 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f61 (data f61)))
    (hmet : (demandClauses f61 requests61).all (clauseMet pp)=true)
    (hbudget : ppCost (data f61) pp≤budget f61) : False :=
  no_demand_budget f61 requests61 pp hsub hmet requests61_charge requests61_large hbudget

def requests68 : List Demand := [(((1,10),(5,13)),2),(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests68_valid : requests68.all (demandValid f68)=true := by decide +kernel
theorem requests68_charge : demandChargeOK f68 requests68=true := by decide +kernel
theorem requests68_large : budget f68<mass (demandClauses f68 requests68) := by decide +kernel
theorem demand_excludes68 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f68 (data f68)))
    (hmet : (demandClauses f68 requests68).all (clauseMet pp)=true)
    (hbudget : ppCost (data f68) pp≤budget f68) : False :=
  no_demand_budget f68 requests68 pp hsub hmet requests68_charge requests68_large hbudget

def requests84 : List Demand := [(((1,10),(5,13)),2),(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests84_valid : requests84.all (demandValid f84)=true := by decide +kernel
theorem requests84_charge : demandChargeOK f84 requests84=true := by decide +kernel
theorem requests84_large : budget f84<mass (demandClauses f84 requests84) := by decide +kernel
theorem demand_excludes84 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f84 (data f84)))
    (hmet : (demandClauses f84 requests84).all (clauseMet pp)=true)
    (hbudget : ppCost (data f84) pp≤budget f84) : False :=
  no_demand_budget f84 requests84 pp hsub hmet requests84_charge requests84_large hbudget

def requests87 : List Demand := [(((1,10),(6,14)),2),(((3,12),(8,16)),2)]
theorem requests87_valid : requests87.all (demandValid f87)=true := by decide +kernel
theorem requests87_charge : demandChargeOK f87 requests87=true := by decide +kernel
theorem requests87_large : budget f87<mass (demandClauses f87 requests87) := by decide +kernel
theorem demand_excludes87 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f87 (data f87)))
    (hmet : (demandClauses f87 requests87).all (clauseMet pp)=true)
    (hbudget : ppCost (data f87) pp≤budget f87) : False :=
  no_demand_budget f87 requests87 pp hsub hmet requests87_charge requests87_large hbudget

def requests88 : List Demand := [(((1,10),(6,14)),4)]
theorem requests88_valid : requests88.all (demandValid f88)=true := by decide +kernel
theorem requests88_charge : demandChargeOK f88 requests88=true := by decide +kernel
theorem requests88_large : budget f88<mass (demandClauses f88 requests88) := by decide +kernel
theorem demand_excludes88 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f88 (data f88)))
    (hmet : (demandClauses f88 requests88).all (clauseMet pp)=true)
    (hbudget : ppCost (data f88) pp≤budget f88) : False :=
  no_demand_budget f88 requests88 pp hsub hmet requests88_charge requests88_large hbudget

def requests90 : List Demand := [(((1,10),(5,13)),2),(((3,12),(8,16)),2)]
theorem requests90_valid : requests90.all (demandValid f90)=true := by decide +kernel
theorem requests90_charge : demandChargeOK f90 requests90=true := by decide +kernel
theorem requests90_large : budget f90<mass (demandClauses f90 requests90) := by decide +kernel
theorem demand_excludes90 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f90 (data f90)))
    (hmet : (demandClauses f90 requests90).all (clauseMet pp)=true)
    (hbudget : ppCost (data f90) pp≤budget f90) : False :=
  no_demand_budget f90 requests90 pp hsub hmet requests90_charge requests90_large hbudget

def requests97 : List Demand := [(((1,10),(5,13)),2),(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests97_valid : requests97.all (demandValid f97)=true := by decide +kernel
theorem requests97_charge : demandChargeOK f97 requests97=true := by decide +kernel
theorem requests97_large : budget f97<mass (demandClauses f97 requests97) := by decide +kernel
theorem demand_excludes97 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f97 (data f97)))
    (hmet : (demandClauses f97 requests97).all (clauseMet pp)=true)
    (hbudget : ppCost (data f97) pp≤budget f97) : False :=
  no_demand_budget f97 requests97 pp hsub hmet requests97_charge requests97_large hbudget

def requests98 : List Demand := [(((1,10),(6,14)),2),(((5,13),(11,16)),2)]
theorem requests98_valid : requests98.all (demandValid f98)=true := by decide +kernel
theorem requests98_charge : demandChargeOK f98 requests98=true := by decide +kernel
theorem requests98_large : budget f98<mass (demandClauses f98 requests98) := by decide +kernel
theorem demand_excludes98 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f98 (data f98)))
    (hmet : (demandClauses f98 requests98).all (clauseMet pp)=true)
    (hbudget : ppCost (data f98) pp≤budget f98) : False :=
  no_demand_budget f98 requests98 pp hsub hmet requests98_charge requests98_large hbudget

def requests99 : List Demand := [(((1,10),(6,14)),2),(((5,13),(11,16)),2)]
theorem requests99_valid : requests99.all (demandValid f99)=true := by decide +kernel
theorem requests99_charge : demandChargeOK f99 requests99=true := by decide +kernel
theorem requests99_large : budget f99<mass (demandClauses f99 requests99) := by decide +kernel
theorem demand_excludes99 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f99 (data f99)))
    (hmet : (demandClauses f99 requests99).all (clauseMet pp)=true)
    (hbudget : ppCost (data f99) pp≤budget f99) : False :=
  no_demand_budget f99 requests99 pp hsub hmet requests99_charge requests99_large hbudget

def requests101 : List Demand := [(((2,11),(6,14)),4)]
theorem requests101_valid : requests101.all (demandValid f101)=true := by decide +kernel
theorem requests101_charge : demandChargeOK f101 requests101=true := by decide +kernel
theorem requests101_large : budget f101<mass (demandClauses f101 requests101) := by decide +kernel
theorem demand_excludes101 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f101 (data f101)))
    (hmet : (demandClauses f101 requests101).all (clauseMet pp)=true)
    (hbudget : ppCost (data f101) pp≤budget f101) : False :=
  no_demand_budget f101 requests101 pp hsub hmet requests101_charge requests101_large hbudget

def requests102 : List Demand := [(((1,10),(5,13)),2),(((5,13),(11,16)),2)]
theorem requests102_valid : requests102.all (demandValid f102)=true := by decide +kernel
theorem requests102_charge : demandChargeOK f102 requests102=true := by decide +kernel
theorem requests102_large : budget f102<mass (demandClauses f102 requests102) := by decide +kernel
theorem demand_excludes102 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f102 (data f102)))
    (hmet : (demandClauses f102 requests102).all (clauseMet pp)=true)
    (hbudget : ppCost (data f102) pp≤budget f102) : False :=
  no_demand_budget f102 requests102 pp hsub hmet requests102_charge requests102_large hbudget

def requests103 : List Demand := [(((2,11),(6,14)),4)]
theorem requests103_valid : requests103.all (demandValid f103)=true := by decide +kernel
theorem requests103_charge : demandChargeOK f103 requests103=true := by decide +kernel
theorem requests103_large : budget f103<mass (demandClauses f103 requests103) := by decide +kernel
theorem demand_excludes103 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f103 (data f103)))
    (hmet : (demandClauses f103 requests103).all (clauseMet pp)=true)
    (hbudget : ppCost (data f103) pp≤budget f103) : False :=
  no_demand_budget f103 requests103 pp hsub hmet requests103_charge requests103_large hbudget

def requests104 : List Demand := [(((1,10),(5,13)),2),(((2,11),(6,14)),2),(((5,13),(11,16)),2)]
theorem requests104_valid : requests104.all (demandValid f104)=true := by decide +kernel
theorem requests104_charge : demandChargeOK f104 requests104=true := by decide +kernel
theorem requests104_large : budget f104<mass (demandClauses f104 requests104) := by decide +kernel
theorem demand_excludes104 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f104 (data f104)))
    (hmet : (demandClauses f104 requests104).all (clauseMet pp)=true)
    (hbudget : ppCost (data f104) pp≤budget f104) : False :=
  no_demand_budget f104 requests104 pp hsub hmet requests104_charge requests104_large hbudget

def requests105 : List Demand := [(((1,10),(5,13)),2),(((2,11),(13,16)),2),(((3,12),(8,16)),2)]
theorem requests105_valid : requests105.all (demandValid f105)=true := by decide +kernel
theorem requests105_charge : demandChargeOK f105 requests105=true := by decide +kernel
theorem requests105_large : budget f105<mass (demandClauses f105 requests105) := by decide +kernel
theorem demand_excludes105 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f105 (data f105)))
    (hmet : (demandClauses f105 requests105).all (clauseMet pp)=true)
    (hbudget : ppCost (data f105) pp≤budget f105) : False :=
  no_demand_budget f105 requests105 pp hsub hmet requests105_charge requests105_large hbudget

def requests106 : List Demand := [(((1,10),(5,13)),2),(((2,11),(13,16)),2)]
theorem requests106_valid : requests106.all (demandValid f106)=true := by decide +kernel
theorem requests106_charge : demandChargeOK f106 requests106=true := by decide +kernel
theorem requests106_large : budget f106<mass (demandClauses f106 requests106) := by decide +kernel
theorem demand_excludes106 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f106 (data f106)))
    (hmet : (demandClauses f106 requests106).all (clauseMet pp)=true)
    (hbudget : ppCost (data f106) pp≤budget f106) : False :=
  no_demand_budget f106 requests106 pp hsub hmet requests106_charge requests106_large hbudget

def requests107 : List Demand := [(((1,10),(5,13)),2),(((2,11),(6,14)),2),(((2,11),(13,16)),2)]
theorem requests107_valid : requests107.all (demandValid f107)=true := by decide +kernel
theorem requests107_charge : demandChargeOK f107 requests107=true := by decide +kernel
theorem requests107_large : budget f107<mass (demandClauses f107 requests107) := by decide +kernel
theorem demand_excludes107 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f107 (data f107)))
    (hmet : (demandClauses f107 requests107).all (clauseMet pp)=true)
    (hbudget : ppCost (data f107) pp≤budget f107) : False :=
  no_demand_budget f107 requests107 pp hsub hmet requests107_charge requests107_large hbudget

#print axioms no_demand_budget
#print axioms requests12_valid
#print axioms requests12_charge
#print axioms requests12_large
#print axioms demand_excludes12
#print axioms requests18_valid
#print axioms requests18_charge
#print axioms requests18_large
#print axioms demand_excludes18
#print axioms requests19_valid
#print axioms requests19_charge
#print axioms requests19_large
#print axioms demand_excludes19
#print axioms requests20_valid
#print axioms requests20_charge
#print axioms requests20_large
#print axioms demand_excludes20
#print axioms requests21_valid
#print axioms requests21_charge
#print axioms requests21_large
#print axioms demand_excludes21
#print axioms requests23_valid
#print axioms requests23_charge
#print axioms requests23_large
#print axioms demand_excludes23
#print axioms requests43_valid
#print axioms requests43_charge
#print axioms requests43_large
#print axioms demand_excludes43
#print axioms requests47_valid
#print axioms requests47_charge
#print axioms requests47_large
#print axioms demand_excludes47
#print axioms requests48_valid
#print axioms requests48_charge
#print axioms requests48_large
#print axioms demand_excludes48
#print axioms requests49_valid
#print axioms requests49_charge
#print axioms requests49_large
#print axioms demand_excludes49
#print axioms requests50_valid
#print axioms requests50_charge
#print axioms requests50_large
#print axioms demand_excludes50
#print axioms requests53_valid
#print axioms requests53_charge
#print axioms requests53_large
#print axioms demand_excludes53
#print axioms requests55_valid
#print axioms requests55_charge
#print axioms requests55_large
#print axioms demand_excludes55
#print axioms requests58_valid
#print axioms requests58_charge
#print axioms requests58_large
#print axioms demand_excludes58
#print axioms requests61_valid
#print axioms requests61_charge
#print axioms requests61_large
#print axioms demand_excludes61
#print axioms requests68_valid
#print axioms requests68_charge
#print axioms requests68_large
#print axioms demand_excludes68
#print axioms requests84_valid
#print axioms requests84_charge
#print axioms requests84_large
#print axioms demand_excludes84
#print axioms requests87_valid
#print axioms requests87_charge
#print axioms requests87_large
#print axioms demand_excludes87
#print axioms requests88_valid
#print axioms requests88_charge
#print axioms requests88_large
#print axioms demand_excludes88
#print axioms requests90_valid
#print axioms requests90_charge
#print axioms requests90_large
#print axioms demand_excludes90
#print axioms requests97_valid
#print axioms requests97_charge
#print axioms requests97_large
#print axioms demand_excludes97
#print axioms requests98_valid
#print axioms requests98_charge
#print axioms requests98_large
#print axioms demand_excludes98
#print axioms requests99_valid
#print axioms requests99_charge
#print axioms requests99_large
#print axioms demand_excludes99
#print axioms requests101_valid
#print axioms requests101_charge
#print axioms requests101_large
#print axioms demand_excludes101
#print axioms requests102_valid
#print axioms requests102_charge
#print axioms requests102_large
#print axioms demand_excludes102
#print axioms requests103_valid
#print axioms requests103_charge
#print axioms requests103_large
#print axioms demand_excludes103
#print axioms requests104_valid
#print axioms requests104_charge
#print axioms requests104_large
#print axioms demand_excludes104
#print axioms requests105_valid
#print axioms requests105_charge
#print axioms requests105_large
#print axioms demand_excludes105
#print axioms requests106_valid
#print axioms requests106_charge
#print axioms requests106_large
#print axioms demand_excludes106
#print axioms requests107_valid
#print axioms requests107_charge
#print axioms requests107_large
#print axioms demand_excludes107
end C9EightTwo
