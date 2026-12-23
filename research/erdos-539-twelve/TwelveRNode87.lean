/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn87_b0 : checkBlockP rn87.node block0=true := by decide +kernel
theorem rn87_b1 : checkBlockP rn87.node block1=true := by decide +kernel
theorem rn87_b2 : checkBlockP rn87.node block2=true := by decide +kernel
theorem rn87_b3 : checkBlockP rn87.node block3=true := by decide +kernel
theorem rn87_b4 : checkBlockP rn87.node block4=true := by decide +kernel
theorem rn87_b5 : checkBlockP rn87.node block5=true := by decide +kernel
theorem rn87_b6 : checkBlockP rn87.node (block6.take 4)=true := by decide +kernel
theorem rn87_ok : rcheck rn87=true := by
  apply rcheck_blocks rn87 prefix51
  · exact prefix51_ok
  · simp only [prefix51,List.all_cons,List.all_nil,rn87_b0,rn87_b1,rn87_b2,rn87_b3,rn87_b4,rn87_b5,rn87_b6,Bool.and_self]
#print axioms rn87_ok
end Erdos539Twelve
