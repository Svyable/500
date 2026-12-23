/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node18 : Node := ⟨2,([0,0,0,0,0,1,7,7,8,8,8],[6,6]),[([0,1,1,1,1,7,49,49,56,56,56],[6,6,6]),([1,1,2,2,2,8,50,50,56,56,56],[5,6,6])]⟩
theorem node18_ok : checkNode node18=true := by decide +kernel
def node42 : Node := ⟨2,([0,0,0,0,1,7,8,8,8,8,8],[5,6]),[([1,2,2,2,8,50,56,56,56,57,57],[5,5,6])]⟩
theorem node42_ok : checkNode node42=true := by decide +kernel
def node66 : Node := ⟨2,([0,0,0,1,2,2,2,7,8,8,8],[4,6]),[]⟩
theorem node66_ok : checkNode node66=true := by decide +kernel
def node90 : Node := ⟨2,([0,1,1,1,1,1,1,7,7,7,7],[6,6]),[([1,7,7,7,7,8,8,50,50,50,50],[6,6,6]),([1,7,7,7,7,8,8,51,51,51,51],[4,6,6]),([1,7,7,7,8,8,8,49,49,49,49],[6,6,6]),([1,7,7,7,8,8,8,51,51,51,51],[4,6,6]),([1,7,7,8,8,8,8,49,49,49,49],[5,6,6]),([1,7,7,8,8,8,8,49,49,49,49],[6,6,6])]⟩
theorem node90_ok : checkNode node90=true := by decide +kernel
def node114 : Node := ⟨2,([1,1,1,2,7,9,9,9,14,14,14],[4,4]),[]⟩
theorem node114_ok : checkNode node114=true := by decide +kernel
def node138 : Node := ⟨2,([1,1,2,2,7,8,9,9,14,14,15],[4,4]),[]⟩
theorem node138_ok : checkNode node138=true := by decide +kernel
def node162 : Node := ⟨2,([1,2,2,2,2,8,14,14,14,14,15],[4,5]),[]⟩
theorem node162_ok : checkNode node162=true := by decide +kernel
def node186 : Node := ⟨2,([1,2,2,7,7,8,9,9,14,14,15],[4,5]),[]⟩
theorem node186_ok : checkNode node186=true := by decide +kernel
def node210 : Node := ⟨3,([0,0,1,1,8,8,8,49,56,56,56],[6,5,6]),[]⟩
theorem node210_ok : checkNode node210=true := by decide +kernel
def node234 : Node := ⟨3,([0,1,1,8,8,8,49,49,56,56,56],[5,5,6]),[]⟩
theorem node234_ok : checkNode node234=true := by decide +kernel
def node258 : Node := ⟨3,([1,1,2,2,2,8,50,56,56,56,57],[5,5,5]),[]⟩
theorem node258_ok : checkNode node258=true := by decide +kernel
def node282 : Node := ⟨3,([1,2,2,2,8,50,56,56,56,57,57],[5,6,5]),[]⟩
theorem node282_ok : checkNode node282=true := by decide +kernel
def node306 : Node := ⟨3,([7,8,8,8,14,14,14,50,50,50,56],[6,5,6]),[]⟩
theorem node306_ok : checkNode node306=true := by decide +kernel
def shard18 : List Node := [node18,node42,node66,node90,node114,node138,node162,node186,node210,node234,node258,node282,node306]
theorem shard18_ok : shard18.all checkNode=true := by
  simp only [shard18,List.all_cons,List.all_nil,node18_ok,node42_ok,node66_ok,node90_ok,node114_ok,node138_ok,node162_ok,node186_ok,node210_ok,node234_ok,node258_ok,node282_ok,node306_ok,Bool.and_self]
#print axioms shard18_ok
end Erdos539Eleven
