/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject13 : rejectFrame f13=true := by decide +kernel
theorem fastReject41 : rejectFrame f41=true := by decide +kernel
theorem fastReject43 : rejectFrame f43=true := by decide +kernel
#print axioms fastReject13
#print axioms fastReject41
#print axioms fastReject43
end C9NineFour
