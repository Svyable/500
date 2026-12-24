/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node22 : Node := ⟨2,([0,0,0,0,0,1,7,8,8,8,8],[6,6]),[([0,1,1,1,1,7,49,56,56,56,56],[6,6,6]),([1,1,2,2,2,8,50,56,56,56,57],[5,6,6])]⟩
theorem node22_ok : checkNode node22=true := by decide +kernel
def node46 : Node := ⟨2,([0,0,0,1,1,1,1,7,7,7,7],[6,6]),[([0,0,1,7,7,7,7,49,50,50,50],[6,6,6]),([0,0,1,7,8,8,8,49,49,49,49],[6,6,6]),([0,1,1,7,7,7,7,49,50,50,50],[5,6,6]),([0,1,1,7,7,7,7,49,50,50,50],[6,6,6]),([0,1,1,7,8,8,8,49,49,49,49],[5,6,6]),([0,1,1,7,8,8,8,49,49,49,49],[6,6,6])]⟩
theorem node46_ok : checkNode node46=true := by decide +kernel
def node70 : Node := ⟨2,([0,0,0,1,7,7,7,8,8,8,8],[5,6]),[]⟩
theorem node70_ok : checkNode node70=true := by decide +kernel
def node94 : Node := ⟨2,([0,1,1,1,1,1,7,7,7,7,7],[6,6]),[([0,7,7,8,8,8,49,49,50,50,50],[5,6,6])]⟩
theorem node94_ok : checkNode node94=true := by decide +kernel
def node118 : Node := ⟨2,([1,1,1,2,8,9,9,9,14,14,14],[4,4]),[]⟩
theorem node118_ok : checkNode node118=true := by decide +kernel
def node142 : Node := ⟨2,([1,1,2,7,7,7,9,9,14,15,15],[4,5]),[]⟩
theorem node142_ok : checkNode node142=true := by decide +kernel
def node166 : Node := ⟨2,([1,2,2,2,7,7,7,8,8,8,8],[5,6]),[]⟩
theorem node166_ok : checkNode node166=true := by decide +kernel
def node190 : Node := ⟨2,([1,2,2,7,7,9,9,14,14,15,15],[4,4]),[]⟩
theorem node190_ok : checkNode node190=true := by decide +kernel
def node214 : Node := ⟨3,([0,0,1,7,8,8,8,49,49,49,49],[6,6,6]),[]⟩
theorem node214_ok : checkNode node214=true := by decide +kernel
def node238 : Node := ⟨3,([0,1,7,7,7,7,49,49,50,50,50],[6,6,6]),[]⟩
theorem node238_ok : checkNode node238=true := by decide +kernel
def node262 : Node := ⟨3,([1,2,2,2,8,8,8,50,56,56,56],[5,5,6]),[]⟩
theorem node262_ok : checkNode node262=true := by decide +kernel
def node286 : Node := ⟨3,([1,7,7,7,7,8,8,51,51,51,51],[4,5,6]),[]⟩
theorem node286_ok : checkNode node286=true := by decide +kernel
def node310 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,56],[5,5,6]),[]⟩
theorem node310_ok : checkNode node310=true := by decide +kernel
def shard22 : List Node := [node22,node46,node70,node94,node118,node142,node166,node190,node214,node238,node262,node286,node310]
theorem shard22_ok : shard22.all checkNode=true := by
  simp only [shard22,List.all_cons,List.all_nil,node22_ok,node46_ok,node70_ok,node94_ok,node118_ok,node142_ok,node166_ok,node190_ok,node214_ok,node238_ok,node262_ok,node286_ok,node310_ok,Bool.and_self]
#print axioms shard22_ok
end Erdos539Eleven
