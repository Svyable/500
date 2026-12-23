/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn56_b0 : checkBlockP rn56.node block0=true := by decide +kernel
theorem rn56_b1 : checkBlockP rn56.node block1=true := by decide +kernel
theorem rn56_b2 : checkBlockP rn56.node block2=true := by decide +kernel
theorem rn56_b3 : checkBlockP rn56.node block3=true := by decide +kernel
theorem rn56_b4 : checkBlockP rn56.node block4=true := by decide +kernel
theorem rn56_b5 : checkBlockP rn56.node block5=true := by decide +kernel
theorem rn56_b6 : checkBlockP rn56.node block6=true := by decide +kernel
theorem rn56_b7 : checkBlockP rn56.node block7=true := by decide +kernel
theorem rn56_b8 : checkBlockP rn56.node (block8.take 5)=true := by decide +kernel
theorem rn56_ok : rcheck rn56=true := by
  apply rcheck_blocks rn56 prefix68
  · exact prefix68_ok
  · simp only [prefix68,List.all_cons,List.all_nil,rn56_b0,rn56_b1,rn56_b2,rn56_b3,rn56_b4,rn56_b5,rn56_b6,rn56_b7,rn56_b8,Bool.and_self]
#print axioms rn56_ok
end Erdos539Twelve
