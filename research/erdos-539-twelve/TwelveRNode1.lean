/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn1_b0 : checkBlockP rn1.node (block0.take 6)=true := by decide +kernel
theorem rn1_ok : rcheck rn1=true := by
  apply rcheck_blocks rn1 prefix5
  · exact prefix5_ok
  · simp only [prefix5,List.all_cons,List.all_nil,rn1_b0,Bool.and_self]
#print axioms rn1_ok
end Erdos539Twelve
