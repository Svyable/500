/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn48_b0 : checkBlockP rn48.node block0=true := by decide +kernel
theorem rn48_b1 : checkBlockP rn48.node block1=true := by decide +kernel
theorem rn48_b2 : checkBlockP rn48.node block2=true := by decide +kernel
theorem rn48_b3 : checkBlockP rn48.node block3=true := by decide +kernel
theorem rn48_b4 : checkBlockP rn48.node block4=true := by decide +kernel
theorem rn48_b5 : checkBlockP rn48.node block5=true := by decide +kernel
theorem rn48_b6 : checkBlockP rn48.node block6=true := by decide +kernel
theorem rn48_b7 : checkBlockP rn48.node block7=true := by decide +kernel
theorem rn48_b8 : checkBlockP rn48.node (block8.take 6)=true := by decide +kernel
theorem rn48_ok : rcheck rn48=true := by
  apply rcheck_blocks rn48 prefix69
  · exact prefix69_ok
  · simp only [prefix69,List.all_cons,List.all_nil,rn48_b0,rn48_b1,rn48_b2,rn48_b3,rn48_b4,rn48_b5,rn48_b6,rn48_b7,rn48_b8,Bool.and_self]
#print axioms rn48_ok
end Erdos539Twelve
