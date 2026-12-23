/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn103_b0 : checkBlockP rn103.node block0=true := by decide +kernel
theorem rn103_b1 : checkBlockP rn103.node block1=true := by decide +kernel
theorem rn103_b2 : checkBlockP rn103.node block2=true := by decide +kernel
theorem rn103_b3 : checkBlockP rn103.node block3=true := by decide +kernel
theorem rn103_b4 : checkBlockP rn103.node block4=true := by decide +kernel
theorem rn103_b5 : checkBlockP rn103.node block5=true := by decide +kernel
theorem rn103_b6 : checkBlockP rn103.node block6=true := by decide +kernel
theorem rn103_b7 : checkBlockP rn103.node block7=true := by decide +kernel
theorem rn103_b8 : checkBlockP rn103.node block8=true := by decide +kernel
theorem rn103_b9 : checkBlockP rn103.node block9=true := by decide +kernel
theorem rn103_b10 : checkBlockP rn103.node block10=true := by decide +kernel
theorem rn103_b11 : checkBlockP rn103.node block11=true := by decide +kernel
theorem rn103_b12 : checkBlockP rn103.node block12=true := by decide +kernel
theorem rn103_b13 : checkBlockP rn103.node block13=true := by decide +kernel
theorem rn103_b14 : checkBlockP rn103.node block14=true := by decide +kernel
theorem rn103_b15 : checkBlockP rn103.node (block15.take 7)=true := by decide +kernel
theorem rn103_ok : rcheck rn103=true := by
  apply rcheck_blocks rn103 prefix126
  · exact prefix126_ok
  · simp only [prefix126,List.all_cons,List.all_nil,rn103_b0,rn103_b1,rn103_b2,rn103_b3,rn103_b4,rn103_b5,rn103_b6,rn103_b7,rn103_b8,rn103_b9,rn103_b10,rn103_b11,rn103_b12,rn103_b13,rn103_b14,rn103_b15,Bool.and_self]
#print axioms rn103_ok
end Erdos539Twelve
