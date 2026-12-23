/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn140_b0 : checkBlockP rn140.node block0=true := by decide +kernel
theorem rn140_b1 : checkBlockP rn140.node block1=true := by decide +kernel
theorem rn140_b2 : checkBlockP rn140.node block2=true := by decide +kernel
theorem rn140_b3 : checkBlockP rn140.node block3=true := by decide +kernel
theorem rn140_b4 : checkBlockP rn140.node block4=true := by decide +kernel
theorem rn140_b5 : checkBlockP rn140.node block5=true := by decide +kernel
theorem rn140_b6 : checkBlockP rn140.node block6=true := by decide +kernel
theorem rn140_b7 : checkBlockP rn140.node block7=true := by decide +kernel
theorem rn140_b8 : checkBlockP rn140.node block8=true := by decide +kernel
theorem rn140_b9 : checkBlockP rn140.node block9=true := by decide +kernel
theorem rn140_b10 : checkBlockP rn140.node block10=true := by decide +kernel
theorem rn140_b11 : checkBlockP rn140.node block11=true := by decide +kernel
theorem rn140_b12 : checkBlockP rn140.node block12=true := by decide +kernel
theorem rn140_b13 : checkBlockP rn140.node block13=true := by decide +kernel
theorem rn140_b14 : checkBlockP rn140.node block14=true := by decide +kernel
theorem rn140_b15 : checkBlockP rn140.node block15=true := by decide +kernel
theorem rn140_b16 : checkBlockP rn140.node (block16.take 6)=true := by decide +kernel
theorem rn140_ok : rcheck rn140=true := by
  apply rcheck_blocks rn140 prefix133
  · exact prefix133_ok
  · simp only [prefix133,List.all_cons,List.all_nil,rn140_b0,rn140_b1,rn140_b2,rn140_b3,rn140_b4,rn140_b5,rn140_b6,rn140_b7,rn140_b8,rn140_b9,rn140_b10,rn140_b11,rn140_b12,rn140_b13,rn140_b14,rn140_b15,rn140_b16,Bool.and_self]
#print axioms rn140_ok
end Erdos539Twelve
