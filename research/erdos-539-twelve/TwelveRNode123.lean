/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn123_b0 : checkBlockP rn123.node block0=true := by decide +kernel
theorem rn123_b1 : checkBlockP rn123.node block1=true := by decide +kernel
theorem rn123_b2 : checkBlockP rn123.node block2=true := by decide +kernel
theorem rn123_b3 : checkBlockP rn123.node block3=true := by decide +kernel
theorem rn123_b4 : checkBlockP rn123.node block4=true := by decide +kernel
theorem rn123_b5 : checkBlockP rn123.node block5=true := by decide +kernel
theorem rn123_b6 : checkBlockP rn123.node block6=true := by decide +kernel
theorem rn123_b7 : checkBlockP rn123.node block7=true := by decide +kernel
theorem rn123_b8 : checkBlockP rn123.node block8=true := by decide +kernel
theorem rn123_b9 : checkBlockP rn123.node block9=true := by decide +kernel
theorem rn123_b10 : checkBlockP rn123.node block10=true := by decide +kernel
theorem rn123_b11 : checkBlockP rn123.node block11=true := by decide +kernel
theorem rn123_b12 : checkBlockP rn123.node block12=true := by decide +kernel
theorem rn123_b13 : checkBlockP rn123.node block13=true := by decide +kernel
theorem rn123_b14 : checkBlockP rn123.node block14=true := by decide +kernel
theorem rn123_b15 : checkBlockP rn123.node (block15.take 1)=true := by decide +kernel
theorem rn123_ok : rcheck rn123=true := by
  apply rcheck_blocks rn123 prefix120
  · exact prefix120_ok
  · simp only [prefix120,List.all_cons,List.all_nil,rn123_b0,rn123_b1,rn123_b2,rn123_b3,rn123_b4,rn123_b5,rn123_b6,rn123_b7,rn123_b8,rn123_b9,rn123_b10,rn123_b11,rn123_b12,rn123_b13,rn123_b14,rn123_b15,Bool.and_self]
#print axioms rn123_ok
end Erdos539Twelve
