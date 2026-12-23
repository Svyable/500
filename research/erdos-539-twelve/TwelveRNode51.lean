/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn51_b0 : checkBlockP rn51.node block0=true := by decide +kernel
theorem rn51_b1 : checkBlockP rn51.node block1=true := by decide +kernel
theorem rn51_b2 : checkBlockP rn51.node block2=true := by decide +kernel
theorem rn51_b3 : checkBlockP rn51.node block3=true := by decide +kernel
theorem rn51_b4 : checkBlockP rn51.node block4=true := by decide +kernel
theorem rn51_b5 : checkBlockP rn51.node block5=true := by decide +kernel
theorem rn51_b6 : checkBlockP rn51.node (block6.take 7)=true := by decide +kernel
theorem rn51_ok : rcheck rn51=true := by
  apply rcheck_blocks rn51 prefix54
  · exact prefix54_ok
  · simp only [prefix54,List.all_cons,List.all_nil,rn51_b0,rn51_b1,rn51_b2,rn51_b3,rn51_b4,rn51_b5,rn51_b6,Bool.and_self]
#print axioms rn51_ok
end Erdos539Twelve
