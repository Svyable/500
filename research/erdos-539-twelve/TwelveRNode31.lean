/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn31_b0 : checkBlockP rn31.node block0=true := by decide +kernel
theorem rn31_b1 : checkBlockP rn31.node block1=true := by decide +kernel
theorem rn31_b2 : checkBlockP rn31.node block2=true := by decide +kernel
theorem rn31_b3 : checkBlockP rn31.node (block3.take 1)=true := by decide +kernel
theorem rn31_ok : rcheck rn31=true := by
  apply rcheck_blocks rn31 prefix24
  · exact prefix24_ok
  · simp only [prefix24,List.all_cons,List.all_nil,rn31_b0,rn31_b1,rn31_b2,rn31_b3,Bool.and_self]
#print axioms rn31_ok
end Erdos539Twelve
