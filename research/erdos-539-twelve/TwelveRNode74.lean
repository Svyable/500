/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn74_b0 : checkBlockP rn74.node block0=true := by decide +kernel
theorem rn74_b1 : checkBlockP rn74.node block1=true := by decide +kernel
theorem rn74_b2 : checkBlockP rn74.node block2=true := by decide +kernel
theorem rn74_b3 : checkBlockP rn74.node block3=true := by decide +kernel
theorem rn74_b4 : checkBlockP rn74.node block4=true := by decide +kernel
theorem rn74_b5 : checkBlockP rn74.node block5=true := by decide +kernel
theorem rn74_b6 : checkBlockP rn74.node block6=true := by decide +kernel
theorem rn74_b7 : checkBlockP rn74.node block7=true := by decide +kernel
theorem rn74_b8 : checkBlockP rn74.node block8=true := by decide +kernel
theorem rn74_b9 : checkBlockP rn74.node block9=true := by decide +kernel
theorem rn74_b10 : checkBlockP rn74.node block10=true := by decide +kernel
theorem rn74_b11 : checkBlockP rn74.node block11=true := by decide +kernel
theorem rn74_b12 : checkBlockP rn74.node block12=true := by decide +kernel
theorem rn74_b13 : checkBlockP rn74.node block13=true := by decide +kernel
theorem rn74_b14 : checkBlockP rn74.node block14=true := by decide +kernel
theorem rn74_b15 : checkBlockP rn74.node block15=true := by decide +kernel
theorem rn74_b16 : checkBlockP rn74.node (block16.take 2)=true := by decide +kernel
theorem rn74_ok : rcheck rn74=true := by
  apply rcheck_blocks rn74 prefix129
  · exact prefix129_ok
  · simp only [prefix129,List.all_cons,List.all_nil,rn74_b0,rn74_b1,rn74_b2,rn74_b3,rn74_b4,rn74_b5,rn74_b6,rn74_b7,rn74_b8,rn74_b9,rn74_b10,rn74_b11,rn74_b12,rn74_b13,rn74_b14,rn74_b15,rn74_b16,Bool.and_self]
#print axioms rn74_ok
end Erdos539Twelve
