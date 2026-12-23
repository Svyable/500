/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn136_b0 : checkBlockP rn136.node block0=true := by decide +kernel
theorem rn136_b1 : checkBlockP rn136.node block1=true := by decide +kernel
theorem rn136_b2 : checkBlockP rn136.node block2=true := by decide +kernel
theorem rn136_b3 : checkBlockP rn136.node block3=true := by decide +kernel
theorem rn136_b4 : checkBlockP rn136.node block4=true := by decide +kernel
theorem rn136_b5 : checkBlockP rn136.node block5=true := by decide +kernel
theorem rn136_b6 : checkBlockP rn136.node block6=true := by decide +kernel
theorem rn136_b7 : checkBlockP rn136.node block7=true := by decide +kernel
theorem rn136_b8 : checkBlockP rn136.node block8=true := by decide +kernel
theorem rn136_b9 : checkBlockP rn136.node block9=true := by decide +kernel
theorem rn136_b10 : checkBlockP rn136.node block10=true := by decide +kernel
theorem rn136_b11 : checkBlockP rn136.node block11=true := by decide +kernel
theorem rn136_b12 : checkBlockP rn136.node block12=true := by decide +kernel
theorem rn136_b13 : checkBlockP rn136.node block13=true := by decide +kernel
theorem rn136_b14 : checkBlockP rn136.node (block14.take 2)=true := by decide +kernel
theorem rn136_ok : rcheck rn136=true := by
  apply rcheck_blocks rn136 prefix113
  · exact prefix113_ok
  · simp only [prefix113,List.all_cons,List.all_nil,rn136_b0,rn136_b1,rn136_b2,rn136_b3,rn136_b4,rn136_b5,rn136_b6,rn136_b7,rn136_b8,rn136_b9,rn136_b10,rn136_b11,rn136_b12,rn136_b13,rn136_b14,Bool.and_self]
#print axioms rn136_ok
end Erdos539Twelve
