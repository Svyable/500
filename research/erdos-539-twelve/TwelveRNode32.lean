/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn32_b0 : checkBlockP rn32.node block0=true := by decide +kernel
theorem rn32_b1 : checkBlockP rn32.node block1=true := by decide +kernel
theorem rn32_b2 : checkBlockP rn32.node block2=true := by decide +kernel
theorem rn32_b3 : checkBlockP rn32.node block3=true := by decide +kernel
theorem rn32_b4 : checkBlockP rn32.node block4=true := by decide +kernel
theorem rn32_b5 : checkBlockP rn32.node block5=true := by decide +kernel
theorem rn32_b6 : checkBlockP rn32.node block6=true := by decide +kernel
theorem rn32_b7 : checkBlockP rn32.node block7=true := by decide +kernel
theorem rn32_b8 : checkBlockP rn32.node block8=true := by decide +kernel
theorem rn32_b9 : checkBlockP rn32.node (block9.take 1)=true := by decide +kernel
theorem rn32_ok : rcheck rn32=true := by
  apply rcheck_blocks rn32 prefix72
  · exact prefix72_ok
  · simp only [prefix72,List.all_cons,List.all_nil,rn32_b0,rn32_b1,rn32_b2,rn32_b3,rn32_b4,rn32_b5,rn32_b6,rn32_b7,rn32_b8,rn32_b9,Bool.and_self]
#print axioms rn32_ok
end Erdos539Twelve
