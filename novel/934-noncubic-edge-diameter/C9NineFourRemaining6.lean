/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject59 : rejectFrame f59=true := by decide +kernel
theorem fastReject62 : rejectFrame f62=true := by decide +kernel
theorem fastReject69 : rejectFrame f69=true := by decide +kernel
theorem fastReject71 : rejectFrame f71=true := by decide +kernel
#print axioms fastReject59
#print axioms fastReject62
#print axioms fastReject69
#print axioms fastReject71
end C9NineFour
