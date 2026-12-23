/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn116_b0 : checkBlockP rn116.node block0=true := by decide +kernel
theorem rn116_b1 : checkBlockP rn116.node block1=true := by decide +kernel
theorem rn116_b2 : checkBlockP rn116.node block2=true := by decide +kernel
theorem rn116_b3 : checkBlockP rn116.node block3=true := by decide +kernel
theorem rn116_b4 : checkBlockP rn116.node block4=true := by decide +kernel
theorem rn116_b5 : checkBlockP rn116.node block5=true := by decide +kernel
theorem rn116_b6 : checkBlockP rn116.node block6=true := by decide +kernel
theorem rn116_b7 : checkBlockP rn116.node block7=true := by decide +kernel
theorem rn116_b8 : checkBlockP rn116.node block8=true := by decide +kernel
theorem rn116_b9 : checkBlockP rn116.node (block9.take 3)=true := by decide +kernel
theorem rn116_ok : rcheck rn116=true := by
  apply rcheck_blocks rn116 prefix74
  · exact prefix74_ok
  · simp only [prefix74,List.all_cons,List.all_nil,rn116_b0,rn116_b1,rn116_b2,rn116_b3,rn116_b4,rn116_b5,rn116_b6,rn116_b7,rn116_b8,rn116_b9,Bool.and_self]
#print axioms rn116_ok
end Erdos539Twelve
