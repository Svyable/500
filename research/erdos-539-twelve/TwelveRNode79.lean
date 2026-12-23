/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn79_b0 : checkBlockP rn79.node block0=true := by decide +kernel
theorem rn79_b1 : checkBlockP rn79.node block1=true := by decide +kernel
theorem rn79_b2 : checkBlockP rn79.node block2=true := by decide +kernel
theorem rn79_b3 : checkBlockP rn79.node block3=true := by decide +kernel
theorem rn79_b4 : checkBlockP rn79.node block4=true := by decide +kernel
theorem rn79_b5 : checkBlockP rn79.node (block5.take 3)=true := by decide +kernel
theorem rn79_ok : rcheck rn79=true := by
  apply rcheck_blocks rn79 prefix42
  · exact prefix42_ok
  · simp only [prefix42,List.all_cons,List.all_nil,rn79_b0,rn79_b1,rn79_b2,rn79_b3,rn79_b4,rn79_b5,Bool.and_self]
#print axioms rn79_ok
end Erdos539Twelve
