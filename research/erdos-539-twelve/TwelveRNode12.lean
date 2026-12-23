/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn12_b0 : checkBlockP rn12.node (block0.take 5)=true := by decide +kernel
theorem rn12_ok : rcheck rn12=true := by
  apply rcheck_blocks rn12 prefix4
  · exact prefix4_ok
  · simp only [prefix4,List.all_cons,List.all_nil,rn12_b0,Bool.and_self]
#print axioms rn12_ok
end Erdos539Twelve
