/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourDemandCharge
@[expose] public section
namespace C9NineFour
open C9Loss4
def requests0 : List Demand := [(((9,14),(11,16)),1)]
theorem requests0_valid : requests0.all (demandValid f0)=true := by decide +kernel
theorem requests0_charge : demandChargeOK f0 requests0=true := by decide +kernel
theorem requests0_large : budget f0<mass (demandClauses f0 requests0) := by decide +kernel
theorem demand_excludes0 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f0 (data f0)))
    (hmet : (demandClauses f0 requests0).all (clauseMet pp)=true)
    (hbudget : ppCost (data f0) pp≤budget f0) : False :=
  no_demand_budget f0 requests0 pp hsub hmet requests0_charge requests0_large hbudget

def requests3 : List Demand := [(((3,12),(7,16)),1)]
theorem requests3_valid : requests3.all (demandValid f3)=true := by decide +kernel
theorem requests3_charge : demandChargeOK f3 requests3=true := by decide +kernel
theorem requests3_large : budget f3<mass (demandClauses f3 requests3) := by decide +kernel
theorem demand_excludes3 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f3 (data f3)))
    (hmet : (demandClauses f3 requests3).all (clauseMet pp)=true)
    (hbudget : ppCost (data f3) pp≤budget f3) : False :=
  no_demand_budget f3 requests3 pp hsub hmet requests3_charge requests3_large hbudget

def requests7 : List Demand := [(((9,14),(11,16)),1)]
theorem requests7_valid : requests7.all (demandValid f7)=true := by decide +kernel
theorem requests7_charge : demandChargeOK f7 requests7=true := by decide +kernel
theorem requests7_large : budget f7<mass (demandClauses f7 requests7) := by decide +kernel
theorem demand_excludes7 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f7 (data f7)))
    (hmet : (demandClauses f7 requests7).all (clauseMet pp)=true)
    (hbudget : ppCost (data f7) pp≤budget f7) : False :=
  no_demand_budget f7 requests7 pp hsub hmet requests7_charge requests7_large hbudget

def requests9 : List Demand := [(((1,10),(13,16)),1)]
theorem requests9_valid : requests9.all (demandValid f9)=true := by decide +kernel
theorem requests9_charge : demandChargeOK f9 requests9=true := by decide +kernel
theorem requests9_large : budget f9<mass (demandClauses f9 requests9) := by decide +kernel
theorem demand_excludes9 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f9 (data f9)))
    (hmet : (demandClauses f9 requests9).all (clauseMet pp)=true)
    (hbudget : ppCost (data f9) pp≤budget f9) : False :=
  no_demand_budget f9 requests9 pp hsub hmet requests9_charge requests9_large hbudget

def requests10 : List Demand := [(((2,11),(6,15)),1)]
theorem requests10_valid : requests10.all (demandValid f10)=true := by decide +kernel
theorem requests10_charge : demandChargeOK f10 requests10=true := by decide +kernel
theorem requests10_large : budget f10<mass (demandClauses f10 requests10) := by decide +kernel
theorem demand_excludes10 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f10 (data f10)))
    (hmet : (demandClauses f10 requests10).all (clauseMet pp)=true)
    (hbudget : ppCost (data f10) pp≤budget f10) : False :=
  no_demand_budget f10 requests10 pp hsub hmet requests10_charge requests10_large hbudget

def requests12 : List Demand := [(((2,11),(6,15)),1)]
theorem requests12_valid : requests12.all (demandValid f12)=true := by decide +kernel
theorem requests12_charge : demandChargeOK f12 requests12=true := by decide +kernel
theorem requests12_large : budget f12<mass (demandClauses f12 requests12) := by decide +kernel
theorem demand_excludes12 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f12 (data f12)))
    (hmet : (demandClauses f12 requests12).all (clauseMet pp)=true)
    (hbudget : ppCost (data f12) pp≤budget f12) : False :=
  no_demand_budget f12 requests12 pp hsub hmet requests12_charge requests12_large hbudget

def requests16 : List Demand := [(((3,12),(7,16)),1)]
theorem requests16_valid : requests16.all (demandValid f16)=true := by decide +kernel
theorem requests16_charge : demandChargeOK f16 requests16=true := by decide +kernel
theorem requests16_large : budget f16<mass (demandClauses f16 requests16) := by decide +kernel
theorem demand_excludes16 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f16 (data f16)))
    (hmet : (demandClauses f16 requests16).all (clauseMet pp)=true)
    (hbudget : ppCost (data f16) pp≤budget f16) : False :=
  no_demand_budget f16 requests16 pp hsub hmet requests16_charge requests16_large hbudget

def requests18 : List Demand := [(((2,11),(14,17)),1)]
theorem requests18_valid : requests18.all (demandValid f18)=true := by decide +kernel
theorem requests18_charge : demandChargeOK f18 requests18=true := by decide +kernel
theorem requests18_large : budget f18<mass (demandClauses f18 requests18) := by decide +kernel
theorem demand_excludes18 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f18 (data f18)))
    (hmet : (demandClauses f18 requests18).all (clauseMet pp)=true)
    (hbudget : ppCost (data f18) pp≤budget f18) : False :=
  no_demand_budget f18 requests18 pp hsub hmet requests18_charge requests18_large hbudget

def requests19 : List Demand := [(((2,11),(14,17)),1)]
theorem requests19_valid : requests19.all (demandValid f19)=true := by decide +kernel
theorem requests19_charge : demandChargeOK f19 requests19=true := by decide +kernel
theorem requests19_large : budget f19<mass (demandClauses f19 requests19) := by decide +kernel
theorem demand_excludes19 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f19 (data f19)))
    (hmet : (demandClauses f19 requests19).all (clauseMet pp)=true)
    (hbudget : ppCost (data f19) pp≤budget f19) : False :=
  no_demand_budget f19 requests19 pp hsub hmet requests19_charge requests19_large hbudget

def requests20 : List Demand := [(((2,11),(14,17)),1)]
theorem requests20_valid : requests20.all (demandValid f20)=true := by decide +kernel
theorem requests20_charge : demandChargeOK f20 requests20=true := by decide +kernel
theorem requests20_large : budget f20<mass (demandClauses f20 requests20) := by decide +kernel
theorem demand_excludes20 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f20 (data f20)))
    (hmet : (demandClauses f20 requests20).all (clauseMet pp)=true)
    (hbudget : ppCost (data f20) pp≤budget f20) : False :=
  no_demand_budget f20 requests20 pp hsub hmet requests20_charge requests20_large hbudget

def requests22 : List Demand := [(((2,11),(14,17)),1)]
theorem requests22_valid : requests22.all (demandValid f22)=true := by decide +kernel
theorem requests22_charge : demandChargeOK f22 requests22=true := by decide +kernel
theorem requests22_large : budget f22<mass (demandClauses f22 requests22) := by decide +kernel
theorem demand_excludes22 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f22 (data f22)))
    (hmet : (demandClauses f22 requests22).all (clauseMet pp)=true)
    (hbudget : ppCost (data f22) pp≤budget f22) : False :=
  no_demand_budget f22 requests22 pp hsub hmet requests22_charge requests22_large hbudget

def requests24 : List Demand := [(((2,11),(14,17)),1)]
theorem requests24_valid : requests24.all (demandValid f24)=true := by decide +kernel
theorem requests24_charge : demandChargeOK f24 requests24=true := by decide +kernel
theorem requests24_large : budget f24<mass (demandClauses f24 requests24) := by decide +kernel
theorem demand_excludes24 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f24 (data f24)))
    (hmet : (demandClauses f24 requests24).all (clauseMet pp)=true)
    (hbudget : ppCost (data f24) pp≤budget f24) : False :=
  no_demand_budget f24 requests24 pp hsub hmet requests24_charge requests24_large hbudget

def requests25 : List Demand := [(((6,15),(9,12)),1)]
theorem requests25_valid : requests25.all (demandValid f25)=true := by decide +kernel
theorem requests25_charge : demandChargeOK f25 requests25=true := by decide +kernel
theorem requests25_large : budget f25<mass (demandClauses f25 requests25) := by decide +kernel
theorem demand_excludes25 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f25 (data f25)))
    (hmet : (demandClauses f25 requests25).all (clauseMet pp)=true)
    (hbudget : ppCost (data f25) pp≤budget f25) : False :=
  no_demand_budget f25 requests25 pp hsub hmet requests25_charge requests25_large hbudget

def requests26 : List Demand := [(((1,10),(13,16)),1)]
theorem requests26_valid : requests26.all (demandValid f26)=true := by decide +kernel
theorem requests26_charge : demandChargeOK f26 requests26=true := by decide +kernel
theorem requests26_large : budget f26<mass (demandClauses f26 requests26) := by decide +kernel
theorem demand_excludes26 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f26 (data f26)))
    (hmet : (demandClauses f26 requests26).all (clauseMet pp)=true)
    (hbudget : ppCost (data f26) pp≤budget f26) : False :=
  no_demand_budget f26 requests26 pp hsub hmet requests26_charge requests26_large hbudget

def requests27 : List Demand := [(((6,15),(9,12)),1)]
theorem requests27_valid : requests27.all (demandValid f27)=true := by decide +kernel
theorem requests27_charge : demandChargeOK f27 requests27=true := by decide +kernel
theorem requests27_large : budget f27<mass (demandClauses f27 requests27) := by decide +kernel
theorem demand_excludes27 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f27 (data f27)))
    (hmet : (demandClauses f27 requests27).all (clauseMet pp)=true)
    (hbudget : ppCost (data f27) pp≤budget f27) : False :=
  no_demand_budget f27 requests27 pp hsub hmet requests27_charge requests27_large hbudget

def requests28 : List Demand := [(((1,10),(13,16)),1)]
theorem requests28_valid : requests28.all (demandValid f28)=true := by decide +kernel
theorem requests28_charge : demandChargeOK f28 requests28=true := by decide +kernel
theorem requests28_large : budget f28<mass (demandClauses f28 requests28) := by decide +kernel
theorem demand_excludes28 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f28 (data f28)))
    (hmet : (demandClauses f28 requests28).all (clauseMet pp)=true)
    (hbudget : ppCost (data f28) pp≤budget f28) : False :=
  no_demand_budget f28 requests28 pp hsub hmet requests28_charge requests28_large hbudget

def requests29 : List Demand := [(((1,10),(13,16)),1)]
theorem requests29_valid : requests29.all (demandValid f29)=true := by decide +kernel
theorem requests29_charge : demandChargeOK f29 requests29=true := by decide +kernel
theorem requests29_large : budget f29<mass (demandClauses f29 requests29) := by decide +kernel
theorem demand_excludes29 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f29 (data f29)))
    (hmet : (demandClauses f29 requests29).all (clauseMet pp)=true)
    (hbudget : ppCost (data f29) pp≤budget f29) : False :=
  no_demand_budget f29 requests29 pp hsub hmet requests29_charge requests29_large hbudget

def requests31 : List Demand := [(((1,10),(13,16)),1)]
theorem requests31_valid : requests31.all (demandValid f31)=true := by decide +kernel
theorem requests31_charge : demandChargeOK f31 requests31=true := by decide +kernel
theorem requests31_large : budget f31<mass (demandClauses f31 requests31) := by decide +kernel
theorem demand_excludes31 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f31 (data f31)))
    (hmet : (demandClauses f31 requests31).all (clauseMet pp)=true)
    (hbudget : ppCost (data f31) pp≤budget f31) : False :=
  no_demand_budget f31 requests31 pp hsub hmet requests31_charge requests31_large hbudget

def requests32 : List Demand := [(((1,10),(13,16)),1)]
theorem requests32_valid : requests32.all (demandValid f32)=true := by decide +kernel
theorem requests32_charge : demandChargeOK f32 requests32=true := by decide +kernel
theorem requests32_large : budget f32<mass (demandClauses f32 requests32) := by decide +kernel
theorem demand_excludes32 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f32 (data f32)))
    (hmet : (demandClauses f32 requests32).all (clauseMet pp)=true)
    (hbudget : ppCost (data f32) pp≤budget f32) : False :=
  no_demand_budget f32 requests32 pp hsub hmet requests32_charge requests32_large hbudget

def requests34 : List Demand := [(((6,15),(9,12)),1)]
theorem requests34_valid : requests34.all (demandValid f34)=true := by decide +kernel
theorem requests34_charge : demandChargeOK f34 requests34=true := by decide +kernel
theorem requests34_large : budget f34<mass (demandClauses f34 requests34) := by decide +kernel
theorem demand_excludes34 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f34 (data f34)))
    (hmet : (demandClauses f34 requests34).all (clauseMet pp)=true)
    (hbudget : ppCost (data f34) pp≤budget f34) : False :=
  no_demand_budget f34 requests34 pp hsub hmet requests34_charge requests34_large hbudget

def requests35 : List Demand := [(((6,15),(9,12)),1)]
theorem requests35_valid : requests35.all (demandValid f35)=true := by decide +kernel
theorem requests35_charge : demandChargeOK f35 requests35=true := by decide +kernel
theorem requests35_large : budget f35<mass (demandClauses f35 requests35) := by decide +kernel
theorem demand_excludes35 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f35 (data f35)))
    (hmet : (demandClauses f35 requests35).all (clauseMet pp)=true)
    (hbudget : ppCost (data f35) pp≤budget f35) : False :=
  no_demand_budget f35 requests35 pp hsub hmet requests35_charge requests35_large hbudget

def requests37 : List Demand := [(((3,12),(7,16)),1)]
theorem requests37_valid : requests37.all (demandValid f37)=true := by decide +kernel
theorem requests37_charge : demandChargeOK f37 requests37=true := by decide +kernel
theorem requests37_large : budget f37<mass (demandClauses f37 requests37) := by decide +kernel
theorem demand_excludes37 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f37 (data f37)))
    (hmet : (demandClauses f37 requests37).all (clauseMet pp)=true)
    (hbudget : ppCost (data f37) pp≤budget f37) : False :=
  no_demand_budget f37 requests37 pp hsub hmet requests37_charge requests37_large hbudget

def requests39 : List Demand := [(((6,15),(9,12)),1)]
theorem requests39_valid : requests39.all (demandValid f39)=true := by decide +kernel
theorem requests39_charge : demandChargeOK f39 requests39=true := by decide +kernel
theorem requests39_large : budget f39<mass (demandClauses f39 requests39) := by decide +kernel
theorem demand_excludes39 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f39 (data f39)))
    (hmet : (demandClauses f39 requests39).all (clauseMet pp)=true)
    (hbudget : ppCost (data f39) pp≤budget f39) : False :=
  no_demand_budget f39 requests39 pp hsub hmet requests39_charge requests39_large hbudget

def requests40 : List Demand := [(((6,15),(9,12)),1)]
theorem requests40_valid : requests40.all (demandValid f40)=true := by decide +kernel
theorem requests40_charge : demandChargeOK f40 requests40=true := by decide +kernel
theorem requests40_large : budget f40<mass (demandClauses f40 requests40) := by decide +kernel
theorem demand_excludes40 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f40 (data f40)))
    (hmet : (demandClauses f40 requests40).all (clauseMet pp)=true)
    (hbudget : ppCost (data f40) pp≤budget f40) : False :=
  no_demand_budget f40 requests40 pp hsub hmet requests40_charge requests40_large hbudget

def requests44 : List Demand := [(((6,15),(9,12)),1)]
theorem requests44_valid : requests44.all (demandValid f44)=true := by decide +kernel
theorem requests44_charge : demandChargeOK f44 requests44=true := by decide +kernel
theorem requests44_large : budget f44<mass (demandClauses f44 requests44) := by decide +kernel
theorem demand_excludes44 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f44 (data f44)))
    (hmet : (demandClauses f44 requests44).all (clauseMet pp)=true)
    (hbudget : ppCost (data f44) pp≤budget f44) : False :=
  no_demand_budget f44 requests44 pp hsub hmet requests44_charge requests44_large hbudget

def requests45 : List Demand := [(((6,15),(9,12)),1)]
theorem requests45_valid : requests45.all (demandValid f45)=true := by decide +kernel
theorem requests45_charge : demandChargeOK f45 requests45=true := by decide +kernel
theorem requests45_large : budget f45<mass (demandClauses f45 requests45) := by decide +kernel
theorem demand_excludes45 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f45 (data f45)))
    (hmet : (demandClauses f45 requests45).all (clauseMet pp)=true)
    (hbudget : ppCost (data f45) pp≤budget f45) : False :=
  no_demand_budget f45 requests45 pp hsub hmet requests45_charge requests45_large hbudget

def requests47 : List Demand := [(((6,15),(9,12)),1)]
theorem requests47_valid : requests47.all (demandValid f47)=true := by decide +kernel
theorem requests47_charge : demandChargeOK f47 requests47=true := by decide +kernel
theorem requests47_large : budget f47<mass (demandClauses f47 requests47) := by decide +kernel
theorem demand_excludes47 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f47 (data f47)))
    (hmet : (demandClauses f47 requests47).all (clauseMet pp)=true)
    (hbudget : ppCost (data f47) pp≤budget f47) : False :=
  no_demand_budget f47 requests47 pp hsub hmet requests47_charge requests47_large hbudget

def requests48 : List Demand := [(((6,15),(9,12)),1)]
theorem requests48_valid : requests48.all (demandValid f48)=true := by decide +kernel
theorem requests48_charge : demandChargeOK f48 requests48=true := by decide +kernel
theorem requests48_large : budget f48<mass (demandClauses f48 requests48) := by decide +kernel
theorem demand_excludes48 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f48 (data f48)))
    (hmet : (demandClauses f48 requests48).all (clauseMet pp)=true)
    (hbudget : ppCost (data f48) pp≤budget f48) : False :=
  no_demand_budget f48 requests48 pp hsub hmet requests48_charge requests48_large hbudget

def requests49 : List Demand := [(((0,9),(5,14)),1)]
theorem requests49_valid : requests49.all (demandValid f49)=true := by decide +kernel
theorem requests49_charge : demandChargeOK f49 requests49=true := by decide +kernel
theorem requests49_large : budget f49<mass (demandClauses f49 requests49) := by decide +kernel
theorem demand_excludes49 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f49 (data f49)))
    (hmet : (demandClauses f49 requests49).all (clauseMet pp)=true)
    (hbudget : ppCost (data f49) pp≤budget f49) : False :=
  no_demand_budget f49 requests49 pp hsub hmet requests49_charge requests49_large hbudget

def requests50 : List Demand := [(((0,9),(5,14)),1)]
theorem requests50_valid : requests50.all (demandValid f50)=true := by decide +kernel
theorem requests50_charge : demandChargeOK f50 requests50=true := by decide +kernel
theorem requests50_large : budget f50<mass (demandClauses f50 requests50) := by decide +kernel
theorem demand_excludes50 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f50 (data f50)))
    (hmet : (demandClauses f50 requests50).all (clauseMet pp)=true)
    (hbudget : ppCost (data f50) pp≤budget f50) : False :=
  no_demand_budget f50 requests50 pp hsub hmet requests50_charge requests50_large hbudget

def requests51 : List Demand := [(((0,9),(5,14)),1)]
theorem requests51_valid : requests51.all (demandValid f51)=true := by decide +kernel
theorem requests51_charge : demandChargeOK f51 requests51=true := by decide +kernel
theorem requests51_large : budget f51<mass (demandClauses f51 requests51) := by decide +kernel
theorem demand_excludes51 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f51 (data f51)))
    (hmet : (demandClauses f51 requests51).all (clauseMet pp)=true)
    (hbudget : ppCost (data f51) pp≤budget f51) : False :=
  no_demand_budget f51 requests51 pp hsub hmet requests51_charge requests51_large hbudget

def requests52 : List Demand := [(((0,9),(5,14)),1)]
theorem requests52_valid : requests52.all (demandValid f52)=true := by decide +kernel
theorem requests52_charge : demandChargeOK f52 requests52=true := by decide +kernel
theorem requests52_large : budget f52<mass (demandClauses f52 requests52) := by decide +kernel
theorem demand_excludes52 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f52 (data f52)))
    (hmet : (demandClauses f52 requests52).all (clauseMet pp)=true)
    (hbudget : ppCost (data f52) pp≤budget f52) : False :=
  no_demand_budget f52 requests52 pp hsub hmet requests52_charge requests52_large hbudget

def requests54 : List Demand := [(((0,9),(5,14)),1)]
theorem requests54_valid : requests54.all (demandValid f54)=true := by decide +kernel
theorem requests54_charge : demandChargeOK f54 requests54=true := by decide +kernel
theorem requests54_large : budget f54<mass (demandClauses f54 requests54) := by decide +kernel
theorem demand_excludes54 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f54 (data f54)))
    (hmet : (demandClauses f54 requests54).all (clauseMet pp)=true)
    (hbudget : ppCost (data f54) pp≤budget f54) : False :=
  no_demand_budget f54 requests54 pp hsub hmet requests54_charge requests54_large hbudget

def requests55 : List Demand := [(((0,9),(5,14)),1)]
theorem requests55_valid : requests55.all (demandValid f55)=true := by decide +kernel
theorem requests55_charge : demandChargeOK f55 requests55=true := by decide +kernel
theorem requests55_large : budget f55<mass (demandClauses f55 requests55) := by decide +kernel
theorem demand_excludes55 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f55 (data f55)))
    (hmet : (demandClauses f55 requests55).all (clauseMet pp)=true)
    (hbudget : ppCost (data f55) pp≤budget f55) : False :=
  no_demand_budget f55 requests55 pp hsub hmet requests55_charge requests55_large hbudget

def requests57 : List Demand := [(((0,9),(5,14)),1)]
theorem requests57_valid : requests57.all (demandValid f57)=true := by decide +kernel
theorem requests57_charge : demandChargeOK f57 requests57=true := by decide +kernel
theorem requests57_large : budget f57<mass (demandClauses f57 requests57) := by decide +kernel
theorem demand_excludes57 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f57 (data f57)))
    (hmet : (demandClauses f57 requests57).all (clauseMet pp)=true)
    (hbudget : ppCost (data f57) pp≤budget f57) : False :=
  no_demand_budget f57 requests57 pp hsub hmet requests57_charge requests57_large hbudget

def requests58 : List Demand := [(((0,9),(5,14)),1)]
theorem requests58_valid : requests58.all (demandValid f58)=true := by decide +kernel
theorem requests58_charge : demandChargeOK f58 requests58=true := by decide +kernel
theorem requests58_large : budget f58<mass (demandClauses f58 requests58) := by decide +kernel
theorem demand_excludes58 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f58 (data f58)))
    (hmet : (demandClauses f58 requests58).all (clauseMet pp)=true)
    (hbudget : ppCost (data f58) pp≤budget f58) : False :=
  no_demand_budget f58 requests58 pp hsub hmet requests58_charge requests58_large hbudget

def requests60 : List Demand := [(((0,9),(5,14)),1)]
theorem requests60_valid : requests60.all (demandValid f60)=true := by decide +kernel
theorem requests60_charge : demandChargeOK f60 requests60=true := by decide +kernel
theorem requests60_large : budget f60<mass (demandClauses f60 requests60) := by decide +kernel
theorem demand_excludes60 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f60 (data f60)))
    (hmet : (demandClauses f60 requests60).all (clauseMet pp)=true)
    (hbudget : ppCost (data f60) pp≤budget f60) : False :=
  no_demand_budget f60 requests60 pp hsub hmet requests60_charge requests60_large hbudget

def requests61 : List Demand := [(((0,9),(5,14)),1)]
theorem requests61_valid : requests61.all (demandValid f61)=true := by decide +kernel
theorem requests61_charge : demandChargeOK f61 requests61=true := by decide +kernel
theorem requests61_large : budget f61<mass (demandClauses f61 requests61) := by decide +kernel
theorem demand_excludes61 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f61 (data f61)))
    (hmet : (demandClauses f61 requests61).all (clauseMet pp)=true)
    (hbudget : ppCost (data f61) pp≤budget f61) : False :=
  no_demand_budget f61 requests61 pp hsub hmet requests61_charge requests61_large hbudget

def requests63 : List Demand := [(((0,9),(5,14)),1)]
theorem requests63_valid : requests63.all (demandValid f63)=true := by decide +kernel
theorem requests63_charge : demandChargeOK f63 requests63=true := by decide +kernel
theorem requests63_large : budget f63<mass (demandClauses f63 requests63) := by decide +kernel
theorem demand_excludes63 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f63 (data f63)))
    (hmet : (demandClauses f63 requests63).all (clauseMet pp)=true)
    (hbudget : ppCost (data f63) pp≤budget f63) : False :=
  no_demand_budget f63 requests63 pp hsub hmet requests63_charge requests63_large hbudget

def requests64 : List Demand := [(((0,9),(5,14)),1)]
theorem requests64_valid : requests64.all (demandValid f64)=true := by decide +kernel
theorem requests64_charge : demandChargeOK f64 requests64=true := by decide +kernel
theorem requests64_large : budget f64<mass (demandClauses f64 requests64) := by decide +kernel
theorem demand_excludes64 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f64 (data f64)))
    (hmet : (demandClauses f64 requests64).all (clauseMet pp)=true)
    (hbudget : ppCost (data f64) pp≤budget f64) : False :=
  no_demand_budget f64 requests64 pp hsub hmet requests64_charge requests64_large hbudget

def requests65 : List Demand := [(((10,14),(12,16)),1)]
theorem requests65_valid : requests65.all (demandValid f65)=true := by decide +kernel
theorem requests65_charge : demandChargeOK f65 requests65=true := by decide +kernel
theorem requests65_large : budget f65<mass (demandClauses f65 requests65) := by decide +kernel
theorem demand_excludes65 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f65 (data f65)))
    (hmet : (demandClauses f65 requests65).all (clauseMet pp)=true)
    (hbudget : ppCost (data f65) pp≤budget f65) : False :=
  no_demand_budget f65 requests65 pp hsub hmet requests65_charge requests65_large hbudget

def requests66 : List Demand := [(((9,13),(11,15)),1)]
theorem requests66_valid : requests66.all (demandValid f66)=true := by decide +kernel
theorem requests66_charge : demandChargeOK f66 requests66=true := by decide +kernel
theorem requests66_large : budget f66<mass (demandClauses f66 requests66) := by decide +kernel
theorem demand_excludes66 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f66 (data f66)))
    (hmet : (demandClauses f66 requests66).all (clauseMet pp)=true)
    (hbudget : ppCost (data f66) pp≤budget f66) : False :=
  no_demand_budget f66 requests66 pp hsub hmet requests66_charge requests66_large hbudget

def requests67 : List Demand := [(((9,13),(11,15)),1)]
theorem requests67_valid : requests67.all (demandValid f67)=true := by decide +kernel
theorem requests67_charge : demandChargeOK f67 requests67=true := by decide +kernel
theorem requests67_large : budget f67<mass (demandClauses f67 requests67) := by decide +kernel
theorem demand_excludes67 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f67 (data f67)))
    (hmet : (demandClauses f67 requests67).all (clauseMet pp)=true)
    (hbudget : ppCost (data f67) pp≤budget f67) : False :=
  no_demand_budget f67 requests67 pp hsub hmet requests67_charge requests67_large hbudget

def requests68 : List Demand := [(((9,13),(11,15)),1)]
theorem requests68_valid : requests68.all (demandValid f68)=true := by decide +kernel
theorem requests68_charge : demandChargeOK f68 requests68=true := by decide +kernel
theorem requests68_large : budget f68<mass (demandClauses f68 requests68) := by decide +kernel
theorem demand_excludes68 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f68 (data f68)))
    (hmet : (demandClauses f68 requests68).all (clauseMet pp)=true)
    (hbudget : ppCost (data f68) pp≤budget f68) : False :=
  no_demand_budget f68 requests68 pp hsub hmet requests68_charge requests68_large hbudget

def requests70 : List Demand := [(((9,13),(11,15)),1)]
theorem requests70_valid : requests70.all (demandValid f70)=true := by decide +kernel
theorem requests70_charge : demandChargeOK f70 requests70=true := by decide +kernel
theorem requests70_large : budget f70<mass (demandClauses f70 requests70) := by decide +kernel
theorem demand_excludes70 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f70 (data f70)))
    (hmet : (demandClauses f70 requests70).all (clauseMet pp)=true)
    (hbudget : ppCost (data f70) pp≤budget f70) : False :=
  no_demand_budget f70 requests70 pp hsub hmet requests70_charge requests70_large hbudget

def requests72 : List Demand := [(((9,13),(11,15)),1)]
theorem requests72_valid : requests72.all (demandValid f72)=true := by decide +kernel
theorem requests72_charge : demandChargeOK f72 requests72=true := by decide +kernel
theorem requests72_large : budget f72<mass (demandClauses f72 requests72) := by decide +kernel
theorem demand_excludes72 (pp : List Edge)
    (hsub : List.Sublist pp (ppAllowed f72 (data f72)))
    (hmet : (demandClauses f72 requests72).all (clauseMet pp)=true)
    (hbudget : ppCost (data f72) pp≤budget f72) : False :=
  no_demand_budget f72 requests72 pp hsub hmet requests72_charge requests72_large hbudget

#print axioms requests0_valid
#print axioms requests0_charge
#print axioms requests0_large
#print axioms demand_excludes0
#print axioms requests3_valid
#print axioms requests3_charge
#print axioms requests3_large
#print axioms demand_excludes3
#print axioms requests7_valid
#print axioms requests7_charge
#print axioms requests7_large
#print axioms demand_excludes7
#print axioms requests9_valid
#print axioms requests9_charge
#print axioms requests9_large
#print axioms demand_excludes9
#print axioms requests10_valid
#print axioms requests10_charge
#print axioms requests10_large
#print axioms demand_excludes10
#print axioms requests12_valid
#print axioms requests12_charge
#print axioms requests12_large
#print axioms demand_excludes12
#print axioms requests16_valid
#print axioms requests16_charge
#print axioms requests16_large
#print axioms demand_excludes16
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
#print axioms requests22_valid
#print axioms requests22_charge
#print axioms requests22_large
#print axioms demand_excludes22
#print axioms requests24_valid
#print axioms requests24_charge
#print axioms requests24_large
#print axioms demand_excludes24
#print axioms requests25_valid
#print axioms requests25_charge
#print axioms requests25_large
#print axioms demand_excludes25
#print axioms requests26_valid
#print axioms requests26_charge
#print axioms requests26_large
#print axioms demand_excludes26
#print axioms requests27_valid
#print axioms requests27_charge
#print axioms requests27_large
#print axioms demand_excludes27
#print axioms requests28_valid
#print axioms requests28_charge
#print axioms requests28_large
#print axioms demand_excludes28
#print axioms requests29_valid
#print axioms requests29_charge
#print axioms requests29_large
#print axioms demand_excludes29
#print axioms requests31_valid
#print axioms requests31_charge
#print axioms requests31_large
#print axioms demand_excludes31
#print axioms requests32_valid
#print axioms requests32_charge
#print axioms requests32_large
#print axioms demand_excludes32
#print axioms requests34_valid
#print axioms requests34_charge
#print axioms requests34_large
#print axioms demand_excludes34
#print axioms requests35_valid
#print axioms requests35_charge
#print axioms requests35_large
#print axioms demand_excludes35
#print axioms requests37_valid
#print axioms requests37_charge
#print axioms requests37_large
#print axioms demand_excludes37
#print axioms requests39_valid
#print axioms requests39_charge
#print axioms requests39_large
#print axioms demand_excludes39
#print axioms requests40_valid
#print axioms requests40_charge
#print axioms requests40_large
#print axioms demand_excludes40
#print axioms requests44_valid
#print axioms requests44_charge
#print axioms requests44_large
#print axioms demand_excludes44
#print axioms requests45_valid
#print axioms requests45_charge
#print axioms requests45_large
#print axioms demand_excludes45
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
#print axioms requests51_valid
#print axioms requests51_charge
#print axioms requests51_large
#print axioms demand_excludes51
#print axioms requests52_valid
#print axioms requests52_charge
#print axioms requests52_large
#print axioms demand_excludes52
#print axioms requests54_valid
#print axioms requests54_charge
#print axioms requests54_large
#print axioms demand_excludes54
#print axioms requests55_valid
#print axioms requests55_charge
#print axioms requests55_large
#print axioms demand_excludes55
#print axioms requests57_valid
#print axioms requests57_charge
#print axioms requests57_large
#print axioms demand_excludes57
#print axioms requests58_valid
#print axioms requests58_charge
#print axioms requests58_large
#print axioms demand_excludes58
#print axioms requests60_valid
#print axioms requests60_charge
#print axioms requests60_large
#print axioms demand_excludes60
#print axioms requests61_valid
#print axioms requests61_charge
#print axioms requests61_large
#print axioms demand_excludes61
#print axioms requests63_valid
#print axioms requests63_charge
#print axioms requests63_large
#print axioms demand_excludes63
#print axioms requests64_valid
#print axioms requests64_charge
#print axioms requests64_large
#print axioms demand_excludes64
#print axioms requests65_valid
#print axioms requests65_charge
#print axioms requests65_large
#print axioms demand_excludes65
#print axioms requests66_valid
#print axioms requests66_charge
#print axioms requests66_large
#print axioms demand_excludes66
#print axioms requests67_valid
#print axioms requests67_charge
#print axioms requests67_large
#print axioms demand_excludes67
#print axioms requests68_valid
#print axioms requests68_charge
#print axioms requests68_large
#print axioms demand_excludes68
#print axioms requests70_valid
#print axioms requests70_charge
#print axioms requests70_large
#print axioms demand_excludes70
#print axioms requests72_valid
#print axioms requests72_charge
#print axioms requests72_large
#print axioms demand_excludes72
end C9NineFour
