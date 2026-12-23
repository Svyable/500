/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn109_b0 : checkBlockP rn109.node block0=true := by decide +kernel
theorem rn109_b1 : checkBlockP rn109.node block1=true := by decide +kernel
theorem rn109_b2 : checkBlockP rn109.node block2=true := by decide +kernel
theorem rn109_b3 : checkBlockP rn109.node block3=true := by decide +kernel
theorem rn109_b4 : checkBlockP rn109.node block4=true := by decide +kernel
theorem rn109_b5 : checkBlockP rn109.node block5=true := by decide +kernel
theorem rn109_b6 : checkBlockP rn109.node block6=true := by decide +kernel
theorem rn109_b7 : checkBlockP rn109.node block7=true := by decide +kernel
theorem rn109_b8 : checkBlockP rn109.node block8=true := by decide +kernel
theorem rn109_b9 : checkBlockP rn109.node (block9.take 7)=true := by decide +kernel
theorem rn109_ok : rcheck rn109=true := by
  apply rcheck_blocks rn109 prefix78
  · exact prefix78_ok
  · simp only [prefix78,List.all_cons,List.all_nil,rn109_b0,rn109_b1,rn109_b2,rn109_b3,rn109_b4,rn109_b5,rn109_b6,rn109_b7,rn109_b8,rn109_b9,Bool.and_self]
#print axioms rn109_ok
end Erdos539Twelve
