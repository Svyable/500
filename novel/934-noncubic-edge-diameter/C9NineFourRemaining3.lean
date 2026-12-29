/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject15 : rejectFrame f15=true := by decide +kernel
theorem fastReject17 : rejectFrame f17=true := by decide +kernel
theorem fastReject21 : rejectFrame f21=true := by decide +kernel
theorem fastReject23 : rejectFrame f23=true := by decide +kernel
#print axioms fastReject15
#print axioms fastReject17
#print axioms fastReject21
#print axioms fastReject23
end C9NineFour
