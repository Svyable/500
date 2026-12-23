/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn106_b0 : checkBlockP rn106.node block0=true := by decide +kernel
theorem rn106_b1 : checkBlockP rn106.node block1=true := by decide +kernel
theorem rn106_b2 : checkBlockP rn106.node block2=true := by decide +kernel
theorem rn106_b3 : checkBlockP rn106.node block3=true := by decide +kernel
theorem rn106_b4 : checkBlockP rn106.node block4=true := by decide +kernel
theorem rn106_b5 : checkBlockP rn106.node block5=true := by decide +kernel
theorem rn106_b6 : checkBlockP rn106.node block6=true := by decide +kernel
theorem rn106_b7 : checkBlockP rn106.node (block7.take 4)=true := by decide +kernel
theorem rn106_ok : rcheck rn106=true := by
  apply rcheck_blocks rn106 prefix59
  · exact prefix59_ok
  · simp only [prefix59,List.all_cons,List.all_nil,rn106_b0,rn106_b1,rn106_b2,rn106_b3,rn106_b4,rn106_b5,rn106_b6,rn106_b7,Bool.and_self]
#print axioms rn106_ok
end Erdos539Twelve
