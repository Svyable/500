/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject1 : rejectFrame f1=true := by decide +kernel
theorem fastReject2 : rejectFrame f2=true := by decide +kernel
theorem fastReject4 : rejectFrame f4=true := by decide +kernel
theorem fastReject5 : rejectFrame f5=true := by decide +kernel
#print axioms fastReject1
#print axioms fastReject2
#print axioms fastReject4
#print axioms fastReject5
end C9NineFour
