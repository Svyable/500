/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn23_b0 : checkBlockP rn23.node block0=true := by decide +kernel
theorem rn23_b1 : checkBlockP rn23.node block1=true := by decide +kernel
theorem rn23_b2 : checkBlockP rn23.node block2=true := by decide +kernel
theorem rn23_b3 : checkBlockP rn23.node (block3.take 4)=true := by decide +kernel
theorem rn23_ok : rcheck rn23=true := by
  apply rcheck_blocks rn23 prefix27
  · exact prefix27_ok
  · simp only [prefix27,List.all_cons,List.all_nil,rn23_b0,rn23_b1,rn23_b2,rn23_b3,Bool.and_self]
#print axioms rn23_ok
end Erdos539Twelve
