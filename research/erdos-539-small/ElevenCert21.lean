/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node21 : Node := ⟨2,([0,0,0,0,0,1,7,8,8,8,8],[6,5]),[([0,1,1,1,1,7,49,56,56,56,56],[6,6,5]),([1,1,2,2,2,8,50,56,56,56,57],[5,6,5])]⟩
theorem node21_ok : checkNode node21=true := by decide +kernel
def node45 : Node := ⟨2,([0,0,0,0,2,2,2,8,8,8,8],[4,6]),[]⟩
theorem node45_ok : checkNode node45=true := by decide +kernel
def node69 : Node := ⟨2,([0,0,0,1,7,7,7,7,8,8,8],[6,6]),[]⟩
theorem node69_ok : checkNode node69=true := by decide +kernel
def node93 : Node := ⟨2,([0,1,1,1,1,1,7,7,7,7,7],[6,5]),[([0,7,7,8,8,8,49,49,50,50,50],[5,6,5])]⟩
theorem node93_ok : checkNode node93=true := by decide +kernel
def node117 : Node := ⟨2,([1,1,1,2,7,9,9,14,14,15,15],[5,4]),[]⟩
theorem node117_ok : checkNode node117=true := by decide +kernel
def node141 : Node := ⟨2,([1,1,2,2,7,9,9,14,14,15,15],[4,4]),[]⟩
theorem node141_ok : checkNode node141=true := by decide +kernel
def node165 : Node := ⟨2,([1,2,2,2,7,7,7,7,8,8,8],[4,6]),[]⟩
theorem node165_ok : checkNode node165=true := by decide +kernel
def node189 : Node := ⟨2,([1,2,2,7,7,8,9,14,15,15,15],[5,4]),[]⟩
theorem node189_ok : checkNode node189=true := by decide +kernel
def node213 : Node := ⟨3,([0,0,1,7,7,50,50,50,56,56,56],[6,6,5]),[]⟩
theorem node213_ok : checkNode node213=true := by decide +kernel
def node237 : Node := ⟨3,([0,1,7,7,7,7,49,49,50,50,50],[6,6,5]),[]⟩
theorem node237_ok : checkNode node237=true := by decide +kernel
def node261 : Node := ⟨3,([1,1,2,2,2,8,50,56,56,56,57],[5,6,6]),[]⟩
theorem node261_ok : checkNode node261=true := by decide +kernel
def node285 : Node := ⟨3,([1,7,7,7,7,8,8,50,50,50,50],[6,6,6]),[]⟩
theorem node285_ok : checkNode node285=true := by decide +kernel
def node309 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,56],[5,5,5]),[]⟩
theorem node309_ok : checkNode node309=true := by decide +kernel
def shard21 : List Node := [node21,node45,node69,node93,node117,node141,node165,node189,node213,node237,node261,node285,node309]
theorem shard21_ok : shard21.all checkNode=true := by
  simp only [shard21,List.all_cons,List.all_nil,node21_ok,node45_ok,node69_ok,node93_ok,node117_ok,node141_ok,node165_ok,node189_ok,node213_ok,node237_ok,node261_ok,node285_ok,node309_ok,Bool.and_self]
#print axioms shard21_ok
end Erdos539Eleven
