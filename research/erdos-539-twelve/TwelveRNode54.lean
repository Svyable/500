/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn54_b0 : checkBlockP rn54.node block0=true := by decide +kernel
theorem rn54_b1 : checkBlockP rn54.node block1=true := by decide +kernel
theorem rn54_b2 : checkBlockP rn54.node block2=true := by decide +kernel
theorem rn54_b3 : checkBlockP rn54.node block3=true := by decide +kernel
theorem rn54_b4 : checkBlockP rn54.node block4=true := by decide +kernel
theorem rn54_b5 : checkBlockP rn54.node (block5.take 7)=true := by decide +kernel
theorem rn54_ok : rcheck rn54=true := by
  apply rcheck_blocks rn54 prefix46
  · exact prefix46_ok
  · simp only [prefix46,List.all_cons,List.all_nil,rn54_b0,rn54_b1,rn54_b2,rn54_b3,rn54_b4,rn54_b5,Bool.and_self]
#print axioms rn54_ok
end Erdos539Twelve
