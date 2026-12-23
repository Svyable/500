/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn124_b0 : checkBlockP rn124.node block0=true := by decide +kernel
theorem rn124_b1 : checkBlockP rn124.node block1=true := by decide +kernel
theorem rn124_b2 : checkBlockP rn124.node block2=true := by decide +kernel
theorem rn124_b3 : checkBlockP rn124.node block3=true := by decide +kernel
theorem rn124_b4 : checkBlockP rn124.node block4=true := by decide +kernel
theorem rn124_b5 : checkBlockP rn124.node block5=true := by decide +kernel
theorem rn124_b6 : checkBlockP rn124.node block6=true := by decide +kernel
theorem rn124_b7 : checkBlockP rn124.node block7=true := by decide +kernel
theorem rn124_b8 : checkBlockP rn124.node block8=true := by decide +kernel
theorem rn124_b9 : checkBlockP rn124.node block9=true := by decide +kernel
theorem rn124_b10 : checkBlockP rn124.node block10=true := by decide +kernel
theorem rn124_b11 : checkBlockP rn124.node block11=true := by decide +kernel
theorem rn124_b12 : checkBlockP rn124.node block12=true := by decide +kernel
theorem rn124_b13 : checkBlockP rn124.node block13=true := by decide +kernel
theorem rn124_b14 : checkBlockP rn124.node block14=true := by decide +kernel
theorem rn124_ok : rcheck rn124=true := by
  apply rcheck_blocks rn124 prefix119
  · exact prefix119_ok
  · simp only [prefix119,List.all_cons,List.all_nil,rn124_b0,rn124_b1,rn124_b2,rn124_b3,rn124_b4,rn124_b5,rn124_b6,rn124_b7,rn124_b8,rn124_b9,rn124_b10,rn124_b11,rn124_b12,rn124_b13,rn124_b14,Bool.and_self]
#print axioms rn124_ok
end Erdos539Twelve
