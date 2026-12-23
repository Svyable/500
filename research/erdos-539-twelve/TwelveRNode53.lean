/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn53_b0 : checkBlockP rn53.node block0=true := by decide +kernel
theorem rn53_b1 : checkBlockP rn53.node block1=true := by decide +kernel
theorem rn53_b2 : checkBlockP rn53.node block2=true := by decide +kernel
theorem rn53_b3 : checkBlockP rn53.node block3=true := by decide +kernel
theorem rn53_b4 : checkBlockP rn53.node block4=true := by decide +kernel
theorem rn53_b5 : checkBlockP rn53.node (block5.take 6)=true := by decide +kernel
theorem rn53_ok : rcheck rn53=true := by
  apply rcheck_blocks rn53 prefix45
  · exact prefix45_ok
  · simp only [prefix45,List.all_cons,List.all_nil,rn53_b0,rn53_b1,rn53_b2,rn53_b3,rn53_b4,rn53_b5,Bool.and_self]
#print axioms rn53_ok
end Erdos539Twelve
