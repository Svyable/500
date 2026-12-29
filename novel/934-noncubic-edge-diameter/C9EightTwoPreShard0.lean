/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9EightTwoPreReject
@[expose] public section
namespace C9EightTwo
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preReject0 : rejectPreFrame f0=true := by decide +kernel
theorem preReject1 : rejectPreFrame f1=true := by decide +kernel
theorem preReject2 : rejectPreFrame f2=true := by decide +kernel
theorem preReject3 : rejectPreFrame f3=true := by decide +kernel
theorem preReject5 : rejectPreFrame f5=true := by decide +kernel
theorem preReject6 : rejectPreFrame f6=true := by decide +kernel
theorem preReject7 : rejectPreFrame f7=true := by decide +kernel
theorem preReject8 : rejectPreFrame f8=true := by decide +kernel
theorem preReject10 : rejectPreFrame f10=true := by decide +kernel
theorem preReject11 : rejectPreFrame f11=true := by decide +kernel
theorem preReject13 : rejectPreFrame f13=true := by decide +kernel
theorem preReject15 : rejectPreFrame f15=true := by decide +kernel
theorem preReject16 : rejectPreFrame f16=true := by decide +kernel
theorem preReject17 : rejectPreFrame f17=true := by decide +kernel
theorem preReject24 : rejectPreFrame f24=true := by decide +kernel
theorem preReject25 : rejectPreFrame f25=true := by decide +kernel
theorem preReject27 : rejectPreFrame f27=true := by decide +kernel
theorem preReject29 : rejectPreFrame f29=true := by decide +kernel
#print axioms preReject0
#print axioms preReject1
#print axioms preReject2
#print axioms preReject3
#print axioms preReject5
#print axioms preReject6
#print axioms preReject7
#print axioms preReject8
#print axioms preReject10
#print axioms preReject11
#print axioms preReject13
#print axioms preReject15
#print axioms preReject16
#print axioms preReject17
#print axioms preReject24
#print axioms preReject25
#print axioms preReject27
#print axioms preReject29
end C9EightTwo
