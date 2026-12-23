/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn11_b0 : checkBlockP rn11.node (block0.take 4)=true := by decide +kernel
theorem rn11_ok : rcheck rn11=true := by
  apply rcheck_blocks rn11 prefix3
  · exact prefix3_ok
  · simp only [prefix3,List.all_cons,List.all_nil,rn11_b0,Bool.and_self]
#print axioms rn11_ok
end Erdos539Twelve
