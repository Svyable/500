/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn122_b0 : checkBlockP rn122.node block0=true := by decide +kernel
theorem rn122_b1 : checkBlockP rn122.node block1=true := by decide +kernel
theorem rn122_b2 : checkBlockP rn122.node block2=true := by decide +kernel
theorem rn122_b3 : checkBlockP rn122.node block3=true := by decide +kernel
theorem rn122_b4 : checkBlockP rn122.node block4=true := by decide +kernel
theorem rn122_b5 : checkBlockP rn122.node block5=true := by decide +kernel
theorem rn122_b6 : checkBlockP rn122.node block6=true := by decide +kernel
theorem rn122_b7 : checkBlockP rn122.node block7=true := by decide +kernel
theorem rn122_b8 : checkBlockP rn122.node block8=true := by decide +kernel
theorem rn122_b9 : checkBlockP rn122.node block9=true := by decide +kernel
theorem rn122_b10 : checkBlockP rn122.node block10=true := by decide +kernel
theorem rn122_b11 : checkBlockP rn122.node block11=true := by decide +kernel
theorem rn122_b12 : checkBlockP rn122.node block12=true := by decide +kernel
theorem rn122_b13 : checkBlockP rn122.node block13=true := by decide +kernel
theorem rn122_b14 : checkBlockP rn122.node block14=true := by decide +kernel
theorem rn122_b15 : checkBlockP rn122.node block15=true := by decide +kernel
theorem rn122_b16 : checkBlockP rn122.node block16=true := by decide +kernel
theorem rn122_b17 : checkBlockP rn122.node (block17.take 6)=true := by decide +kernel
theorem rn122_ok : rcheck rn122=true := by
  apply rcheck_blocks rn122 prefix141
  · exact prefix141_ok
  · simp only [prefix141,List.all_cons,List.all_nil,rn122_b0,rn122_b1,rn122_b2,rn122_b3,rn122_b4,rn122_b5,rn122_b6,rn122_b7,rn122_b8,rn122_b9,rn122_b10,rn122_b11,rn122_b12,rn122_b13,rn122_b14,rn122_b15,rn122_b16,rn122_b17,Bool.and_self]
#print axioms rn122_ok
end Erdos539Twelve
