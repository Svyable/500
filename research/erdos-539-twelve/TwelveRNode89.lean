/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn89_b0 : checkBlockP rn89.node block0=true := by decide +kernel
theorem rn89_b1 : checkBlockP rn89.node block1=true := by decide +kernel
theorem rn89_b2 : checkBlockP rn89.node block2=true := by decide +kernel
theorem rn89_b3 : checkBlockP rn89.node block3=true := by decide +kernel
theorem rn89_b4 : checkBlockP rn89.node block4=true := by decide +kernel
theorem rn89_b5 : checkBlockP rn89.node block5=true := by decide +kernel
theorem rn89_b6 : checkBlockP rn89.node block6=true := by decide +kernel
theorem rn89_b7 : checkBlockP rn89.node (block7.take 5)=true := by decide +kernel
theorem rn89_ok : rcheck rn89=true := by
  apply rcheck_blocks rn89 prefix60
  · exact prefix60_ok
  · simp only [prefix60,List.all_cons,List.all_nil,rn89_b0,rn89_b1,rn89_b2,rn89_b3,rn89_b4,rn89_b5,rn89_b6,rn89_b7,Bool.and_self]
#print axioms rn89_ok
end Erdos539Twelve
