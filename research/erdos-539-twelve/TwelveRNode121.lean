/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn121_b0 : checkBlockP rn121.node block0=true := by decide +kernel
theorem rn121_b1 : checkBlockP rn121.node block1=true := by decide +kernel
theorem rn121_b2 : checkBlockP rn121.node block2=true := by decide +kernel
theorem rn121_b3 : checkBlockP rn121.node block3=true := by decide +kernel
theorem rn121_b4 : checkBlockP rn121.node block4=true := by decide +kernel
theorem rn121_b5 : checkBlockP rn121.node block5=true := by decide +kernel
theorem rn121_b6 : checkBlockP rn121.node block6=true := by decide +kernel
theorem rn121_b7 : checkBlockP rn121.node block7=true := by decide +kernel
theorem rn121_b8 : checkBlockP rn121.node block8=true := by decide +kernel
theorem rn121_b9 : checkBlockP rn121.node block9=true := by decide +kernel
theorem rn121_b10 : checkBlockP rn121.node block10=true := by decide +kernel
theorem rn121_b11 : checkBlockP rn121.node block11=true := by decide +kernel
theorem rn121_b12 : checkBlockP rn121.node block12=true := by decide +kernel
theorem rn121_b13 : checkBlockP rn121.node block13=true := by decide +kernel
theorem rn121_b14 : checkBlockP rn121.node block14=true := by decide +kernel
theorem rn121_b15 : checkBlockP rn121.node (block15.take 2)=true := by decide +kernel
theorem rn121_ok : rcheck rn121=true := by
  apply rcheck_blocks rn121 prefix121
  · exact prefix121_ok
  · simp only [prefix121,List.all_cons,List.all_nil,rn121_b0,rn121_b1,rn121_b2,rn121_b3,rn121_b4,rn121_b5,rn121_b6,rn121_b7,rn121_b8,rn121_b9,rn121_b10,rn121_b11,rn121_b12,rn121_b13,rn121_b14,rn121_b15,Bool.and_self]
#print axioms rn121_ok
end Erdos539Twelve
