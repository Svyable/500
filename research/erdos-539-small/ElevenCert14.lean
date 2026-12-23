/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node14 : Node := ⟨2,([0,0,0,0,0,0,1,7,8,8,8],[6,6]),[([0,0,1,1,1,1,7,49,56,56,56],[6,6,6]),([1,1,1,2,2,2,8,50,56,56,56],[5,6,6])]⟩
theorem node14_ok : checkNode node14=true := by decide +kernel
def node38 : Node := ⟨2,([0,0,0,0,1,7,7,8,8,8,8],[5,6]),[([1,2,2,2,8,50,50,56,56,56,57],[5,5,6])]⟩
theorem node38_ok : checkNode node38=true := by decide +kernel
def node62 : Node := ⟨2,([0,0,0,1,1,7,7,8,8,8,8],[6,5]),[]⟩
theorem node62_ok : checkNode node62=true := by decide +kernel
def node86 : Node := ⟨2,([0,0,1,1,1,1,1,7,7,7,7],[6,6]),[([0,1,7,7,8,8,8,49,49,49,49],[6,6,6]),([0,1,7,8,8,8,8,49,49,49,49],[5,6,6]),([0,1,7,8,8,8,8,49,49,49,49],[6,6,6])]⟩
theorem node86_ok : checkNode node86=true := by decide +kernel
def node110 : Node := ⟨2,([1,1,1,2,7,7,7,8,9,9,9],[4,6]),[]⟩
theorem node110_ok : checkNode node110=true := by decide +kernel
def node134 : Node := ⟨2,([1,1,2,2,7,7,9,9,14,14,15],[4,4]),[]⟩
theorem node134_ok : checkNode node134=true := by decide +kernel
def node158 : Node := ⟨2,([1,2,2,2,2,7,7,7,7,8,8],[4,5]),[]⟩
theorem node158_ok : checkNode node158=true := by decide +kernel
def node182 : Node := ⟨2,([1,2,2,7,7,7,9,9,14,15,15],[4,5]),[]⟩
theorem node182_ok : checkNode node182=true := by decide +kernel
def node206 : Node := ⟨3,([0,0,1,1,1,1,7,49,56,56,56],[6,6,6]),[]⟩
theorem node206_ok : checkNode node206=true := by decide +kernel
def node230 : Node := ⟨3,([0,1,1,7,7,50,50,50,56,56,56],[6,6,5]),[]⟩
theorem node230_ok : checkNode node230=true := by decide +kernel
def node254 : Node := ⟨3,([1,1,2,2,2,8,8,50,56,56,56],[5,5,6]),[]⟩
theorem node254_ok : checkNode node254=true := by decide +kernel
def node278 : Node := ⟨3,([1,2,2,2,8,50,50,56,56,56,57],[5,6,5]),[]⟩
theorem node278_ok : checkNode node278=true := by decide +kernel
def node302 : Node := ⟨3,([7,7,8,14,14,14,50,50,50,56,57],[5,5,6]),[]⟩
theorem node302_ok : checkNode node302=true := by decide +kernel
def node326 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,57,57],[6,5,6]),[]⟩
theorem node326_ok : checkNode node326=true := by decide +kernel
def shard14 : List Node := [node14,node38,node62,node86,node110,node134,node158,node182,node206,node230,node254,node278,node302,node326]
theorem shard14_ok : shard14.all checkNode=true := by
  simp only [shard14,List.all_cons,List.all_nil,node14_ok,node38_ok,node62_ok,node86_ok,node110_ok,node134_ok,node158_ok,node182_ok,node206_ok,node230_ok,node254_ok,node278_ok,node302_ok,node326_ok,Bool.and_self]
#print axioms shard14_ok
end Erdos539Eleven
