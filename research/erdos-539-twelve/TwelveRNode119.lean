/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn119_b0 : checkBlockP rn119.node block0=true := by decide +kernel
theorem rn119_b1 : checkBlockP rn119.node block1=true := by decide +kernel
theorem rn119_b2 : checkBlockP rn119.node block2=true := by decide +kernel
theorem rn119_b3 : checkBlockP rn119.node block3=true := by decide +kernel
theorem rn119_b4 : checkBlockP rn119.node block4=true := by decide +kernel
theorem rn119_b5 : checkBlockP rn119.node block5=true := by decide +kernel
theorem rn119_b6 : checkBlockP rn119.node block6=true := by decide +kernel
theorem rn119_b7 : checkBlockP rn119.node block7=true := by decide +kernel
theorem rn119_b8 : checkBlockP rn119.node block8=true := by decide +kernel
theorem rn119_b9 : checkBlockP rn119.node block9=true := by decide +kernel
theorem rn119_b10 : checkBlockP rn119.node block10=true := by decide +kernel
theorem rn119_b11 : checkBlockP rn119.node block11=true := by decide +kernel
theorem rn119_b12 : checkBlockP rn119.node block12=true := by decide +kernel
theorem rn119_b13 : checkBlockP rn119.node (block13.take 7)=true := by decide +kernel
theorem rn119_ok : rcheck rn119=true := by
  apply rcheck_blocks rn119 prefix110
  · exact prefix110_ok
  · simp only [prefix110,List.all_cons,List.all_nil,rn119_b0,rn119_b1,rn119_b2,rn119_b3,rn119_b4,rn119_b5,rn119_b6,rn119_b7,rn119_b8,rn119_b9,rn119_b10,rn119_b11,rn119_b12,rn119_b13,Bool.and_self]
#print axioms rn119_ok
end Erdos539Twelve
