/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9EightTwoPreReject
@[expose] public section
namespace C9EightTwo
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem preReject30 : rejectPreFrame f30=true := by decide +kernel
theorem preReject31 : rejectPreFrame f31=true := by decide +kernel
theorem preReject33 : rejectPreFrame f33=true := by decide +kernel
theorem preReject35 : rejectPreFrame f35=true := by decide +kernel
theorem preReject36 : rejectPreFrame f36=true := by decide +kernel
theorem preReject38 : rejectPreFrame f38=true := by decide +kernel
theorem preReject39 : rejectPreFrame f39=true := by decide +kernel
theorem preReject41 : rejectPreFrame f41=true := by decide +kernel
theorem preReject42 : rejectPreFrame f42=true := by decide +kernel
theorem preReject45 : rejectPreFrame f45=true := by decide +kernel
theorem preReject46 : rejectPreFrame f46=true := by decide +kernel
theorem preReject52 : rejectPreFrame f52=true := by decide +kernel
theorem preReject56 : rejectPreFrame f56=true := by decide +kernel
theorem preReject60 : rejectPreFrame f60=true := by decide +kernel
theorem preReject63 : rejectPreFrame f63=true := by decide +kernel
theorem preReject64 : rejectPreFrame f64=true := by decide +kernel
theorem preReject66 : rejectPreFrame f66=true := by decide +kernel
theorem preReject67 : rejectPreFrame f67=true := by decide +kernel
#print axioms preReject30
#print axioms preReject31
#print axioms preReject33
#print axioms preReject35
#print axioms preReject36
#print axioms preReject38
#print axioms preReject39
#print axioms preReject41
#print axioms preReject42
#print axioms preReject45
#print axioms preReject46
#print axioms preReject52
#print axioms preReject56
#print axioms preReject60
#print axioms preReject63
#print axioms preReject64
#print axioms preReject66
#print axioms preReject67
end C9EightTwo
