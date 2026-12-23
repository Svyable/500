/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn14_b0 : checkBlockP rn14.node block0=true := by decide +kernel
theorem rn14_b1 : checkBlockP rn14.node block1=true := by decide +kernel
theorem rn14_b2 : checkBlockP rn14.node block2=true := by decide +kernel
theorem rn14_b3 : checkBlockP rn14.node block3=true := by decide +kernel
theorem rn14_b4 : checkBlockP rn14.node (block4.take 5)=true := by decide +kernel
theorem rn14_ok : rcheck rn14=true := by
  apply rcheck_blocks rn14 prefix36
  · exact prefix36_ok
  · simp only [prefix36,List.all_cons,List.all_nil,rn14_b0,rn14_b1,rn14_b2,rn14_b3,rn14_b4,Bool.and_self]
#print axioms rn14_ok
end Erdos539Twelve
