/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn34_b0 : checkBlockP rn34.node block0=true := by decide +kernel
theorem rn34_b1 : checkBlockP rn34.node block1=true := by decide +kernel
theorem rn34_b2 : checkBlockP rn34.node block2=true := by decide +kernel
theorem rn34_ok : rcheck rn34=true := by
  apply rcheck_blocks rn34 prefix23
  · exact prefix23_ok
  · simp only [prefix23,List.all_cons,List.all_nil,rn34_b0,rn34_b1,rn34_b2,Bool.and_self]
#print axioms rn34_ok
end Erdos539Twelve
