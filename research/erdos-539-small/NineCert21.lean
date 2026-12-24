/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node21 : Node := ⟨2,([0,0,0,0,1,1,6,6,7],[5,5]),[([0,1,1,1,6,6,36,36,42],[5,5,5])]⟩
theorem node21_ok : checkNode node21=true := by decide +kernel
def node45 : Node := ⟨2,([0,0,0,2,2,2,7,7,7],[3,5]),[]⟩
theorem node45_ok : checkNode node45=true := by decide +kernel
def node69 : Node := ⟨2,([0,0,1,6,6,6,7,7,7],[5,5]),[]⟩
theorem node69_ok : checkNode node69=true := by decide +kernel
def node93 : Node := ⟨2,([0,1,1,2,2,2,6,6,7],[3,5]),[]⟩
theorem node93_ok : checkNode node93=true := by decide +kernel
def node117 : Node := ⟨2,([1,1,1,2,2,2,6,6,6],[3,5]),[]⟩
theorem node117_ok : checkNode node117=true := by decide +kernel
def node141 : Node := ⟨2,([1,1,2,2,6,6,7,7,12],[4,4]),[]⟩
theorem node141_ok : checkNode node141=true := by decide +kernel
def node165 : Node := ⟨2,([1,1,2,6,7,8,8,12,12],[3,4]),[]⟩
theorem node165_ok : checkNode node165=true := by decide +kernel
def node189 : Node := ⟨2,([1,2,2,3,3,6,6,7,7],[4,5]),[]⟩
theorem node189_ok : checkNode node189=true := by decide +kernel
def node213 : Node := ⟨2,([1,2,2,7,8,8,12,13,13],[4,3]),[]⟩
theorem node213_ok : checkNode node213=true := by decide +kernel
def node237 : Node := ⟨2,([2,2,3,3,3,6,6,7,7],[4,5]),[]⟩
theorem node237_ok : checkNode node237=true := by decide +kernel
def node261 : Node := ⟨2,([2,3,4,4,6,6,7,7,8],[3,5]),[]⟩
theorem node261_ok : checkNode node261=true := by decide +kernel
def node285 : Node := ⟨3,([0,1,1,1,6,6,36,36,42],[5,5,5]),[]⟩
theorem node285_ok : checkNode node285=true := by decide +kernel
def shard21 : List Node := [node21,node45,node69,node93,node117,node141,node165,node189,node213,node237,node261,node285]
theorem shard21_ok : shard21.all checkNode=true := by
  simp only [shard21,List.all_cons,List.all_nil,node21_ok,node45_ok,node69_ok,node93_ok,node117_ok,node141_ok,node165_ok,node189_ok,node213_ok,node237_ok,node261_ok,node285_ok,Bool.and_self]
#print axioms shard21_ok
end Erdos539Nine
