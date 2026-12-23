/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn99_b0 : checkBlockP rn99.node block0=true := by decide +kernel
theorem rn99_b1 : checkBlockP rn99.node block1=true := by decide +kernel
theorem rn99_b2 : checkBlockP rn99.node block2=true := by decide +kernel
theorem rn99_b3 : checkBlockP rn99.node block3=true := by decide +kernel
theorem rn99_b4 : checkBlockP rn99.node block4=true := by decide +kernel
theorem rn99_b5 : checkBlockP rn99.node block5=true := by decide +kernel
theorem rn99_b6 : checkBlockP rn99.node block6=true := by decide +kernel
theorem rn99_b7 : checkBlockP rn99.node block7=true := by decide +kernel
theorem rn99_b8 : checkBlockP rn99.node block8=true := by decide +kernel
theorem rn99_b9 : checkBlockP rn99.node block9=true := by decide +kernel
theorem rn99_b10 : checkBlockP rn99.node (block10.take 3)=true := by decide +kernel
theorem rn99_ok : rcheck rn99=true := by
  apply rcheck_blocks rn99 prefix82
  · exact prefix82_ok
  · simp only [prefix82,List.all_cons,List.all_nil,rn99_b0,rn99_b1,rn99_b2,rn99_b3,rn99_b4,rn99_b5,rn99_b6,rn99_b7,rn99_b8,rn99_b9,rn99_b10,Bool.and_self]
#print axioms rn99_ok
end Erdos539Twelve
