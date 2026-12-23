/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node22 : Node := ⟨2,([0,0,0,0,1,1,6,7,7],[5,5]),[([0,1,1,1,6,6,36,42,42],[5,5,5])]⟩
theorem node22_ok : checkNode node22=true := by decide +kernel
def node46 : Node := ⟨2,([0,0,1,1,1,1,6,6,6],[5,5]),[([0,1,6,6,7,7,36,36,36],[5,5,5]),([0,1,6,7,7,7,36,36,36],[5,5,5])]⟩
theorem node46_ok : checkNode node46=true := by decide +kernel
def node70 : Node := ⟨2,([0,0,1,6,6,7,7,7,7],[5,5]),[]⟩
theorem node70_ok : checkNode node70=true := by decide +kernel
def node94 : Node := ⟨2,([0,1,1,2,2,2,6,7,7],[4,5]),[]⟩
theorem node94_ok : checkNode node94=true := by decide +kernel
def node118 : Node := ⟨2,([1,1,1,2,2,2,6,6,6],[5,5]),[]⟩
theorem node118_ok : checkNode node118=true := by decide +kernel
def node142 : Node := ⟨2,([1,1,2,2,6,6,7,8,12],[3,4]),[]⟩
theorem node142_ok : checkNode node142=true := by decide +kernel
def node166 : Node := ⟨2,([1,1,2,6,7,8,8,12,13],[4,4]),[]⟩
theorem node166_ok : checkNode node166=true := by decide +kernel
def node190 : Node := ⟨2,([1,2,2,3,4,4,6,6,7],[3,5]),[]⟩
theorem node190_ok : checkNode node190=true := by decide +kernel
def node214 : Node := ⟨2,([1,2,3,3,4,4,6,6,7],[3,5]),[]⟩
theorem node214_ok : checkNode node214=true := by decide +kernel
def node238 : Node := ⟨2,([2,2,3,3,4,4,6,6,7],[3,5]),[]⟩
theorem node238_ok : checkNode node238=true := by decide +kernel
def node262 : Node := ⟨2,([2,6,6,7,7,12,12,13,13],[4,4]),[]⟩
theorem node262_ok : checkNode node262=true := by decide +kernel
def node286 : Node := ⟨3,([0,1,1,1,6,6,36,42,42],[5,5,5]),[]⟩
theorem node286_ok : checkNode node286=true := by decide +kernel
def shard22 : List Node := [node22,node46,node70,node94,node118,node142,node166,node190,node214,node238,node262,node286]
theorem shard22_ok : shard22.all checkNode=true := by
  simp only [shard22,List.all_cons,List.all_nil,node22_ok,node46_ok,node70_ok,node94_ok,node118_ok,node142_ok,node166_ok,node190_ok,node214_ok,node238_ok,node262_ok,node286_ok,Bool.and_self]
#print axioms shard22_ok
end Erdos539Nine
