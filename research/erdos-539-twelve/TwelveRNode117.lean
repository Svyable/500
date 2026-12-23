/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn117_b0 : checkBlockP rn117.node block0=true := by decide +kernel
theorem rn117_b1 : checkBlockP rn117.node block1=true := by decide +kernel
theorem rn117_b2 : checkBlockP rn117.node block2=true := by decide +kernel
theorem rn117_b3 : checkBlockP rn117.node block3=true := by decide +kernel
theorem rn117_b4 : checkBlockP rn117.node block4=true := by decide +kernel
theorem rn117_b5 : checkBlockP rn117.node block5=true := by decide +kernel
theorem rn117_b6 : checkBlockP rn117.node block6=true := by decide +kernel
theorem rn117_b7 : checkBlockP rn117.node block7=true := by decide +kernel
theorem rn117_b8 : checkBlockP rn117.node block8=true := by decide +kernel
theorem rn117_b9 : checkBlockP rn117.node block9=true := by decide +kernel
theorem rn117_b10 : checkBlockP rn117.node block10=true := by decide +kernel
theorem rn117_b11 : checkBlockP rn117.node block11=true := by decide +kernel
theorem rn117_b12 : checkBlockP rn117.node block12=true := by decide +kernel
theorem rn117_b13 : checkBlockP rn117.node block13=true := by decide +kernel
theorem rn117_b14 : checkBlockP rn117.node block14=true := by decide +kernel
theorem rn117_b15 : checkBlockP rn117.node (block15.take 3)=true := by decide +kernel
theorem rn117_ok : rcheck rn117=true := by
  apply rcheck_blocks rn117 prefix122
  · exact prefix122_ok
  · simp only [prefix122,List.all_cons,List.all_nil,rn117_b0,rn117_b1,rn117_b2,rn117_b3,rn117_b4,rn117_b5,rn117_b6,rn117_b7,rn117_b8,rn117_b9,rn117_b10,rn117_b11,rn117_b12,rn117_b13,rn117_b14,rn117_b15,Bool.and_self]
#print axioms rn117_ok
end Erdos539Twelve
