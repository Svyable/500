/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn35_b0 : checkBlockP rn35.node block0=true := by decide +kernel
theorem rn35_b1 : checkBlockP rn35.node block1=true := by decide +kernel
theorem rn35_b2 : checkBlockP rn35.node block2=true := by decide +kernel
theorem rn35_b3 : checkBlockP rn35.node block3=true := by decide +kernel
theorem rn35_b4 : checkBlockP rn35.node block4=true := by decide +kernel
theorem rn35_b5 : checkBlockP rn35.node block5=true := by decide +kernel
theorem rn35_b6 : checkBlockP rn35.node block6=true := by decide +kernel
theorem rn35_b7 : checkBlockP rn35.node (block7.take 7)=true := by decide +kernel
theorem rn35_ok : rcheck rn35=true := by
  apply rcheck_blocks rn35 prefix62
  · exact prefix62_ok
  · simp only [prefix62,List.all_cons,List.all_nil,rn35_b0,rn35_b1,rn35_b2,rn35_b3,rn35_b4,rn35_b5,rn35_b6,rn35_b7,Bool.and_self]
#print axioms rn35_ok
end Erdos539Twelve
