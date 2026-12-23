/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn45_b0 : checkBlockP rn45.node block0=true := by decide +kernel
theorem rn45_b1 : checkBlockP rn45.node block1=true := by decide +kernel
theorem rn45_b2 : checkBlockP rn45.node block2=true := by decide +kernel
theorem rn45_b3 : checkBlockP rn45.node block3=true := by decide +kernel
theorem rn45_b4 : checkBlockP rn45.node block4=true := by decide +kernel
theorem rn45_b5 : checkBlockP rn45.node block5=true := by decide +kernel
theorem rn45_b6 : checkBlockP rn45.node block6=true := by decide +kernel
theorem rn45_b7 : checkBlockP rn45.node (block7.take 2)=true := by decide +kernel
theorem rn45_ok : rcheck rn45=true := by
  apply rcheck_blocks rn45 prefix57
  · exact prefix57_ok
  · simp only [prefix57,List.all_cons,List.all_nil,rn45_b0,rn45_b1,rn45_b2,rn45_b3,rn45_b4,rn45_b5,rn45_b6,rn45_b7,Bool.and_self]
#print axioms rn45_ok
end Erdos539Twelve
