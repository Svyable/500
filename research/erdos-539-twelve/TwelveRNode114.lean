/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn114_b0 : checkBlockP rn114.node block0=true := by decide +kernel
theorem rn114_b1 : checkBlockP rn114.node block1=true := by decide +kernel
theorem rn114_b2 : checkBlockP rn114.node block2=true := by decide +kernel
theorem rn114_b3 : checkBlockP rn114.node block3=true := by decide +kernel
theorem rn114_b4 : checkBlockP rn114.node block4=true := by decide +kernel
theorem rn114_b5 : checkBlockP rn114.node block5=true := by decide +kernel
theorem rn114_b6 : checkBlockP rn114.node block6=true := by decide +kernel
theorem rn114_b7 : checkBlockP rn114.node block7=true := by decide +kernel
theorem rn114_b8 : checkBlockP rn114.node block8=true := by decide +kernel
theorem rn114_b9 : checkBlockP rn114.node block9=true := by decide +kernel
theorem rn114_b10 : checkBlockP rn114.node block10=true := by decide +kernel
theorem rn114_b11 : checkBlockP rn114.node block11=true := by decide +kernel
theorem rn114_ok : rcheck rn114=true := by
  apply rcheck_blocks rn114 prefix95
  · exact prefix95_ok
  · simp only [prefix95,List.all_cons,List.all_nil,rn114_b0,rn114_b1,rn114_b2,rn114_b3,rn114_b4,rn114_b5,rn114_b6,rn114_b7,rn114_b8,rn114_b9,rn114_b10,rn114_b11,Bool.and_self]
#print axioms rn114_ok
end Erdos539Twelve
