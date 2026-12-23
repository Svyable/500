/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn102_b0 : checkBlockP rn102.node block0=true := by decide +kernel
theorem rn102_b1 : checkBlockP rn102.node block1=true := by decide +kernel
theorem rn102_b2 : checkBlockP rn102.node block2=true := by decide +kernel
theorem rn102_b3 : checkBlockP rn102.node block3=true := by decide +kernel
theorem rn102_b4 : checkBlockP rn102.node block4=true := by decide +kernel
theorem rn102_b5 : checkBlockP rn102.node block5=true := by decide +kernel
theorem rn102_b6 : checkBlockP rn102.node block6=true := by decide +kernel
theorem rn102_b7 : checkBlockP rn102.node block7=true := by decide +kernel
theorem rn102_b8 : checkBlockP rn102.node block8=true := by decide +kernel
theorem rn102_b9 : checkBlockP rn102.node block9=true := by decide +kernel
theorem rn102_b10 : checkBlockP rn102.node block10=true := by decide +kernel
theorem rn102_b11 : checkBlockP rn102.node block11=true := by decide +kernel
theorem rn102_b12 : checkBlockP rn102.node block12=true := by decide +kernel
theorem rn102_b13 : checkBlockP rn102.node block13=true := by decide +kernel
theorem rn102_b14 : checkBlockP rn102.node block14=true := by decide +kernel
theorem rn102_b15 : checkBlockP rn102.node block15=true := by decide +kernel
theorem rn102_ok : rcheck rn102=true := by
  apply rcheck_blocks rn102 prefix127
  · exact prefix127_ok
  · simp only [prefix127,List.all_cons,List.all_nil,rn102_b0,rn102_b1,rn102_b2,rn102_b3,rn102_b4,rn102_b5,rn102_b6,rn102_b7,rn102_b8,rn102_b9,rn102_b10,rn102_b11,rn102_b12,rn102_b13,rn102_b14,rn102_b15,Bool.and_self]
#print axioms rn102_ok
end Erdos539Twelve
