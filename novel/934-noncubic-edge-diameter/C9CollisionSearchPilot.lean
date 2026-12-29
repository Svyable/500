/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9CollisionSearch
@[expose] public section
namespace C9Collision
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem scanNine42 : scanNine C9NineFour.f42=true := by decide
#print axioms scanNine42
theorem scanEight4 : scanEight C9EightTwo.f4=true := by decide
#print axioms scanEight4
end C9Collision
