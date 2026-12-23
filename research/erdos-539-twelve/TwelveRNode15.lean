/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn15_b0 : checkBlockP rn15.node block0=true := by decide +kernel
theorem rn15_b1 : checkBlockP rn15.node block1=true := by decide +kernel
theorem rn15_b2 : checkBlockP rn15.node block2=true := by decide +kernel
theorem rn15_b3 : checkBlockP rn15.node block3=true := by decide +kernel
theorem rn15_b4 : checkBlockP rn15.node (block4.take 3)=true := by decide +kernel
theorem rn15_ok : rcheck rn15=true := by
  apply rcheck_blocks rn15 prefix34
  · exact prefix34_ok
  · simp only [prefix34,List.all_cons,List.all_nil,rn15_b0,rn15_b1,rn15_b2,rn15_b3,rn15_b4,Bool.and_self]
#print axioms rn15_ok
end Erdos539Twelve
