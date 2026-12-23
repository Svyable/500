/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn110_b0 : checkBlockP rn110.node block0=true := by decide +kernel
theorem rn110_b1 : checkBlockP rn110.node block1=true := by decide +kernel
theorem rn110_b2 : checkBlockP rn110.node block2=true := by decide +kernel
theorem rn110_b3 : checkBlockP rn110.node block3=true := by decide +kernel
theorem rn110_b4 : checkBlockP rn110.node block4=true := by decide +kernel
theorem rn110_b5 : checkBlockP rn110.node block5=true := by decide +kernel
theorem rn110_b6 : checkBlockP rn110.node block6=true := by decide +kernel
theorem rn110_b7 : checkBlockP rn110.node block7=true := by decide +kernel
theorem rn110_b8 : checkBlockP rn110.node block8=true := by decide +kernel
theorem rn110_b9 : checkBlockP rn110.node (block9.take 4)=true := by decide +kernel
theorem rn110_ok : rcheck rn110=true := by
  apply rcheck_blocks rn110 prefix75
  · exact prefix75_ok
  · simp only [prefix75,List.all_cons,List.all_nil,rn110_b0,rn110_b1,rn110_b2,rn110_b3,rn110_b4,rn110_b5,rn110_b6,rn110_b7,rn110_b8,rn110_b9,Bool.and_self]
#print axioms rn110_ok
end Erdos539Twelve
