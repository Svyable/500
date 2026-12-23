/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn52_b0 : checkBlockP rn52.node block0=true := by decide +kernel
theorem rn52_b1 : checkBlockP rn52.node block1=true := by decide +kernel
theorem rn52_b2 : checkBlockP rn52.node block2=true := by decide +kernel
theorem rn52_b3 : checkBlockP rn52.node block3=true := by decide +kernel
theorem rn52_b4 : checkBlockP rn52.node block4=true := by decide +kernel
theorem rn52_b5 : checkBlockP rn52.node (block5.take 5)=true := by decide +kernel
theorem rn52_ok : rcheck rn52=true := by
  apply rcheck_blocks rn52 prefix44
  · exact prefix44_ok
  · simp only [prefix44,List.all_cons,List.all_nil,rn52_b0,rn52_b1,rn52_b2,rn52_b3,rn52_b4,rn52_b5,Bool.and_self]
#print axioms rn52_ok
end Erdos539Twelve
