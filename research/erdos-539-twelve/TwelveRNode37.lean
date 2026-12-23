/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn37_b0 : checkBlockP rn37.node block0=true := by decide +kernel
theorem rn37_b1 : checkBlockP rn37.node block1=true := by decide +kernel
theorem rn37_b2 : checkBlockP rn37.node block2=true := by decide +kernel
theorem rn37_b3 : checkBlockP rn37.node block3=true := by decide +kernel
theorem rn37_b4 : checkBlockP rn37.node block4=true := by decide +kernel
theorem rn37_b5 : checkBlockP rn37.node block5=true := by decide +kernel
theorem rn37_b6 : checkBlockP rn37.node block6=true := by decide +kernel
theorem rn37_b7 : checkBlockP rn37.node (block7.take 6)=true := by decide +kernel
theorem rn37_ok : rcheck rn37=true := by
  apply rcheck_blocks rn37 prefix61
  · exact prefix61_ok
  · simp only [prefix61,List.all_cons,List.all_nil,rn37_b0,rn37_b1,rn37_b2,rn37_b3,rn37_b4,rn37_b5,rn37_b6,rn37_b7,Bool.and_self]
#print axioms rn37_ok
end Erdos539Twelve
