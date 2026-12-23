/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn98_b0 : checkBlockP rn98.node block0=true := by decide +kernel
theorem rn98_b1 : checkBlockP rn98.node block1=true := by decide +kernel
theorem rn98_b2 : checkBlockP rn98.node block2=true := by decide +kernel
theorem rn98_b3 : checkBlockP rn98.node block3=true := by decide +kernel
theorem rn98_b4 : checkBlockP rn98.node block4=true := by decide +kernel
theorem rn98_b5 : checkBlockP rn98.node block5=true := by decide +kernel
theorem rn98_b6 : checkBlockP rn98.node block6=true := by decide +kernel
theorem rn98_b7 : checkBlockP rn98.node block7=true := by decide +kernel
theorem rn98_b8 : checkBlockP rn98.node block8=true := by decide +kernel
theorem rn98_b9 : checkBlockP rn98.node block9=true := by decide +kernel
theorem rn98_b10 : checkBlockP rn98.node (block10.take 2)=true := by decide +kernel
theorem rn98_ok : rcheck rn98=true := by
  apply rcheck_blocks rn98 prefix81
  · exact prefix81_ok
  · simp only [prefix81,List.all_cons,List.all_nil,rn98_b0,rn98_b1,rn98_b2,rn98_b3,rn98_b4,rn98_b5,rn98_b6,rn98_b7,rn98_b8,rn98_b9,rn98_b10,Bool.and_self]
#print axioms rn98_ok
end Erdos539Twelve
