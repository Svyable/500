/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject42 : rejectFrame f42=true := by decide +kernel
theorem fastReject46 : rejectFrame f46=true := by decide +kernel
theorem fastReject53 : rejectFrame f53=true := by decide +kernel
theorem fastReject56 : rejectFrame f56=true := by decide +kernel
#print axioms fastReject42
#print axioms fastReject46
#print axioms fastReject53
#print axioms fastReject56
end C9NineFour
