/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject6 : rejectFrame f6=true := by decide +kernel
theorem fastReject8 : rejectFrame f8=true := by decide +kernel
theorem fastReject11 : rejectFrame f11=true := by decide +kernel
theorem fastReject14 : rejectFrame f14=true := by decide +kernel
#print axioms fastReject6
#print axioms fastReject8
#print axioms fastReject11
#print axioms fastReject14
end C9NineFour
