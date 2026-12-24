/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node15 : Node := ⟨2,([0,0,0,0,0,1,1,7,8,8,8],[5,6]),[([0,1,1,1,1,7,7,49,56,56,56],[6,5,6]),([1,1,2,2,2,8,8,50,56,56,56],[5,5,6])]⟩
theorem node15_ok : checkNode node15=true := by decide +kernel
def node39 : Node := ⟨2,([0,0,0,0,1,7,7,8,8,8,8],[6,5]),[([1,2,2,2,8,50,50,56,56,56,57],[5,6,5])]⟩
theorem node39_ok : checkNode node39=true := by decide +kernel
def node63 : Node := ⟨2,([0,0,0,1,1,7,7,8,8,8,8],[6,6]),[]⟩
theorem node63_ok : checkNode node63=true := by decide +kernel
def node87 : Node := ⟨2,([0,0,1,1,1,1,7,7,7,7,7],[6,5]),[([0,1,7,7,7,7,49,49,50,50,50],[6,6,5]),([0,1,7,7,7,7,49,50,50,50,50],[5,6,5]),([0,1,7,7,7,7,49,50,50,50,50],[6,6,5])]⟩
theorem node87_ok : checkNode node87=true := by decide +kernel
def node111 : Node := ⟨2,([1,1,1,2,7,7,9,9,14,14,15],[4,4]),[]⟩
theorem node111_ok : checkNode node111=true := by decide +kernel
def node135 : Node := ⟨2,([1,1,2,2,7,7,9,9,14,15,15],[4,4]),[]⟩
theorem node135_ok : checkNode node135=true := by decide +kernel
def node159 : Node := ⟨2,([1,2,2,2,2,7,7,7,7,8,8],[4,6]),[]⟩
theorem node159_ok : checkNode node159=true := by decide +kernel
def node183 : Node := ⟨2,([1,2,2,7,7,7,9,9,15,15,15],[4,5]),[]⟩
theorem node183_ok : checkNode node183=true := by decide +kernel
def node207 : Node := ⟨3,([0,0,1,1,7,50,50,50,56,56,56],[5,6,5]),[]⟩
theorem node207_ok : checkNode node207=true := by decide +kernel
def node231 : Node := ⟨3,([0,1,1,7,8,8,8,49,49,49,49],[5,6,6]),[]⟩
theorem node231_ok : checkNode node231=true := by decide +kernel
def node255 : Node := ⟨3,([1,1,2,2,2,8,8,50,56,56,56],[5,6,6]),[]⟩
theorem node255_ok : checkNode node255=true := by decide +kernel
def node279 : Node := ⟨3,([1,2,2,2,8,50,50,56,56,56,57],[5,6,6]),[]⟩
theorem node279_ok : checkNode node279=true := by decide +kernel
def node303 : Node := ⟨3,([7,7,8,14,14,14,50,50,50,56,57],[6,5,5]),[]⟩
theorem node303_ok : checkNode node303=true := by decide +kernel
def shard15 : List Node := [node15,node39,node63,node87,node111,node135,node159,node183,node207,node231,node255,node279,node303]
theorem shard15_ok : shard15.all checkNode=true := by
  simp only [shard15,List.all_cons,List.all_nil,node15_ok,node39_ok,node63_ok,node87_ok,node111_ok,node135_ok,node159_ok,node183_ok,node207_ok,node231_ok,node255_ok,node279_ok,node303_ok,Bool.and_self]
#print axioms shard15_ok
end Erdos539Eleven
