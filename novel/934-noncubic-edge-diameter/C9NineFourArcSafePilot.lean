/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourArcSafe
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem arcSafeReject1 : rejectFrameArcSafe f1=true := by decide +kernel
#print axioms arcSafeReject1
end C9NineFour
