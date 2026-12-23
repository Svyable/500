/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn90_b0 : checkBlockP rn90.node block0=true := by decide +kernel
theorem rn90_b1 : checkBlockP rn90.node block1=true := by decide +kernel
theorem rn90_b2 : checkBlockP rn90.node block2=true := by decide +kernel
theorem rn90_b3 : checkBlockP rn90.node block3=true := by decide +kernel
theorem rn90_b4 : checkBlockP rn90.node block4=true := by decide +kernel
theorem rn90_b5 : checkBlockP rn90.node block5=true := by decide +kernel
theorem rn90_b6 : checkBlockP rn90.node block6=true := by decide +kernel
theorem rn90_b7 : checkBlockP rn90.node block7=true := by decide +kernel
theorem rn90_b8 : checkBlockP rn90.node block8=true := by decide +kernel
theorem rn90_b9 : checkBlockP rn90.node block9=true := by decide +kernel
theorem rn90_b10 : checkBlockP rn90.node block10=true := by decide +kernel
theorem rn90_b11 : checkBlockP rn90.node block11=true := by decide +kernel
theorem rn90_b12 : checkBlockP rn90.node (block12.take 4)=true := by decide +kernel
theorem rn90_ok : rcheck rn90=true := by
  apply rcheck_blocks rn90 prefix99
  · exact prefix99_ok
  · simp only [prefix99,List.all_cons,List.all_nil,rn90_b0,rn90_b1,rn90_b2,rn90_b3,rn90_b4,rn90_b5,rn90_b6,rn90_b7,rn90_b8,rn90_b9,rn90_b10,rn90_b11,rn90_b12,Bool.and_self]
#print axioms rn90_ok
end Erdos539Twelve
