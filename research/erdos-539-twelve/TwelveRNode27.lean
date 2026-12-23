/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn27_b0 : checkBlockP rn27.node block0=true := by decide +kernel
theorem rn27_b1 : checkBlockP rn27.node (block1.take 2)=true := by decide +kernel
theorem rn27_ok : rcheck rn27=true := by
  apply rcheck_blocks rn27 prefix9
  · exact prefix9_ok
  · simp only [prefix9,List.all_cons,List.all_nil,rn27_b0,rn27_b1,Bool.and_self]
#print axioms rn27_ok
end Erdos539Twelve
