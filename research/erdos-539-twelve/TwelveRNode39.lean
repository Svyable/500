/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn39_b0 : checkBlockP rn39.node block0=true := by decide +kernel
theorem rn39_b1 : checkBlockP rn39.node block1=true := by decide +kernel
theorem rn39_b2 : checkBlockP rn39.node block2=true := by decide +kernel
theorem rn39_b3 : checkBlockP rn39.node block3=true := by decide +kernel
theorem rn39_b4 : checkBlockP rn39.node block4=true := by decide +kernel
theorem rn39_b5 : checkBlockP rn39.node (block5.take 4)=true := by decide +kernel
theorem rn39_ok : rcheck rn39=true := by
  apply rcheck_blocks rn39 prefix43
  · exact prefix43_ok
  · simp only [prefix43,List.all_cons,List.all_nil,rn39_b0,rn39_b1,rn39_b2,rn39_b3,rn39_b4,rn39_b5,Bool.and_self]
#print axioms rn39_ok
end Erdos539Twelve
