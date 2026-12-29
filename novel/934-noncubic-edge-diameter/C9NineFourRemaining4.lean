/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem fastReject30 : rejectFrame f30=true := by decide +kernel
theorem fastReject33 : rejectFrame f33=true := by decide +kernel
theorem fastReject36 : rejectFrame f36=true := by decide +kernel
theorem fastReject38 : rejectFrame f38=true := by decide +kernel
#print axioms fastReject30
#print axioms fastReject33
#print axioms fastReject36
#print axioms fastReject38
end C9NineFour
