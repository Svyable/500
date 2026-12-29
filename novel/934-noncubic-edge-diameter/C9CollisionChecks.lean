/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Collision
public import C9EightTwoModel
@[expose] public section
namespace C9Collision
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem eight_core_9 : bad (C9EightTwo.core C9EightTwo.f9) (C9EightTwo.baseEdges C9EightTwo.f9)=true := by decide
#print axioms eight_core_9
theorem eight_core_32 : bad (C9EightTwo.core C9EightTwo.f32) (C9EightTwo.baseEdges C9EightTwo.f32)=true := by decide
#print axioms eight_core_32
theorem eight_core_34 : bad (C9EightTwo.core C9EightTwo.f34) (C9EightTwo.baseEdges C9EightTwo.f34)=true := by decide
#print axioms eight_core_34
theorem eight_core_62 : bad (C9EightTwo.core C9EightTwo.f62) (C9EightTwo.baseEdges C9EightTwo.f62)=true := by decide
#print axioms eight_core_62
theorem eight_core_65 : bad (C9EightTwo.core C9EightTwo.f65) (C9EightTwo.baseEdges C9EightTwo.f65)=true := by decide
#print axioms eight_core_65
theorem eight_core_71 : bad (C9EightTwo.core C9EightTwo.f71) (C9EightTwo.baseEdges C9EightTwo.f71)=true := by decide
#print axioms eight_core_71
theorem nine_core_4 : bad (C9NineFour.core C9NineFour.f4) (C9NineFour.baseEdges C9NineFour.f4)=true := by decide
#print axioms nine_core_4
theorem nine_core_5 : bad (C9NineFour.core C9NineFour.f5) (C9NineFour.baseEdges C9NineFour.f5)=true := by decide
#print axioms nine_core_5
theorem nine_core_8 : bad (C9NineFour.core C9NineFour.f8) (C9NineFour.baseEdges C9NineFour.f8)=true := by decide
#print axioms nine_core_8
theorem nine_core_17 : bad (C9NineFour.core C9NineFour.f17) (C9NineFour.baseEdges C9NineFour.f17)=true := by decide
#print axioms nine_core_17
/-- Cubic K4 has full branching but far fewer than 48 terminal labels. -/
def tetra : C9Loss4.Graph := C9Loss4.addEdges (List.replicate 32 0)
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
theorem full_branching_without_coverage :
    (rootedEnds (adjacency tetra) (0,1)).length=61 ∧
    (distinctEnds (rootedEnds (adjacency tetra) (0,1))).length=6 ∧
    edgeCollision tetra (0,1)=true := by decide
#print axioms full_branching_without_coverage
end C9Collision
