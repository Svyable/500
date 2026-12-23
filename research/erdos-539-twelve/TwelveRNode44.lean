/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn44_b0 : checkBlockP rn44.node block0=true := by decide +kernel
theorem rn44_b1 : checkBlockP rn44.node block1=true := by decide +kernel
theorem rn44_b2 : checkBlockP rn44.node (block2.take 3)=true := by decide +kernel
theorem rn44_ok : rcheck rn44=true := by
  apply rcheck_blocks rn44 prefix18
  · exact prefix18_ok
  · simp only [prefix18,List.all_cons,List.all_nil,rn44_b0,rn44_b1,rn44_b2,Bool.and_self]
#print axioms rn44_ok
end Erdos539Twelve
