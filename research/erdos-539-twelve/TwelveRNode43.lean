/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn43_b0 : checkBlockP rn43.node block0=true := by decide +kernel
theorem rn43_b1 : checkBlockP rn43.node block1=true := by decide +kernel
theorem rn43_b2 : checkBlockP rn43.node (block2.take 5)=true := by decide +kernel
theorem rn43_ok : rcheck rn43=true := by
  apply rcheck_blocks rn43 prefix20
  · exact prefix20_ok
  · simp only [prefix20,List.all_cons,List.all_nil,rn43_b0,rn43_b1,rn43_b2,Bool.and_self]
#print axioms rn43_ok
end Erdos539Twelve
