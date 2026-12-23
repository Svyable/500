/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn13_b0 : checkBlockP rn13.node block0=true := by decide +kernel
theorem rn13_b1 : checkBlockP rn13.node block1=true := by decide +kernel
theorem rn13_b2 : checkBlockP rn13.node block2=true := by decide +kernel
theorem rn13_b3 : checkBlockP rn13.node block3=true := by decide +kernel
theorem rn13_b4 : checkBlockP rn13.node (block4.take 4)=true := by decide +kernel
theorem rn13_ok : rcheck rn13=true := by
  apply rcheck_blocks rn13 prefix35
  · exact prefix35_ok
  · simp only [prefix35,List.all_cons,List.all_nil,rn13_b0,rn13_b1,rn13_b2,rn13_b3,rn13_b4,Bool.and_self]
#print axioms rn13_ok
end Erdos539Twelve
