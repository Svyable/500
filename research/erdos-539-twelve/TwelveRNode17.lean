/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn17_b0 : checkBlockP rn17.node block0=true := by decide +kernel
theorem rn17_b1 : checkBlockP rn17.node block1=true := by decide +kernel
theorem rn17_b2 : checkBlockP rn17.node block2=true := by decide +kernel
theorem rn17_b3 : checkBlockP rn17.node block3=true := by decide +kernel
theorem rn17_ok : rcheck rn17=true := by
  apply rcheck_blocks rn17 prefix31
  · exact prefix31_ok
  · simp only [prefix31,List.all_cons,List.all_nil,rn17_b0,rn17_b1,rn17_b2,rn17_b3,Bool.and_self]
#print axioms rn17_ok
end Erdos539Twelve
