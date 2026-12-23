/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn28_b0 : checkBlockP rn28.node block0=true := by decide +kernel
theorem rn28_b1 : checkBlockP rn28.node (block1.take 3)=true := by decide +kernel
theorem rn28_ok : rcheck rn28=true := by
  apply rcheck_blocks rn28 prefix10
  · exact prefix10_ok
  · simp only [prefix10,List.all_cons,List.all_nil,rn28_b0,rn28_b1,Bool.and_self]
#print axioms rn28_ok
end Erdos539Twelve
