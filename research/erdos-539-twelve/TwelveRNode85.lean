/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn85_b0 : checkBlockP rn85.node block0=true := by decide +kernel
theorem rn85_b1 : checkBlockP rn85.node block1=true := by decide +kernel
theorem rn85_b2 : checkBlockP rn85.node block2=true := by decide +kernel
theorem rn85_b3 : checkBlockP rn85.node block3=true := by decide +kernel
theorem rn85_b4 : checkBlockP rn85.node block4=true := by decide +kernel
theorem rn85_b5 : checkBlockP rn85.node block5=true := by decide +kernel
theorem rn85_b6 : checkBlockP rn85.node (block6.take 6)=true := by decide +kernel
theorem rn85_ok : rcheck rn85=true := by
  apply rcheck_blocks rn85 prefix53
  · exact prefix53_ok
  · simp only [prefix53,List.all_cons,List.all_nil,rn85_b0,rn85_b1,rn85_b2,rn85_b3,rn85_b4,rn85_b5,rn85_b6,Bool.and_self]
#print axioms rn85_ok
end Erdos539Twelve
