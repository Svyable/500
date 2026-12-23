/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node23 : Node := ⟨2,([0,0,0,0,1,1,1,7,8,8,8],[5,6]),[([0,0,1,1,8,8,8,49,56,56,56],[5,5,6]),([0,0,1,1,8,8,8,49,56,56,56],[6,5,6]),([1,2,2,2,8,8,8,50,56,56,56],[5,5,6])]⟩
theorem node23_ok : checkNode node23=true := by decide +kernel
def node47 : Node := ⟨2,([0,0,0,1,1,1,1,7,8,8,8],[6,6]),[]⟩
theorem node47_ok : checkNode node47=true := by decide +kernel
def node71 : Node := ⟨2,([0,0,0,1,7,7,7,8,8,8,8],[6,6]),[]⟩
theorem node71_ok : checkNode node71=true := by decide +kernel
def node95 : Node := ⟨2,([0,1,1,1,1,7,7,7,7,7,7],[6,5]),[]⟩
theorem node95_ok : checkNode node95=true := by decide +kernel
def node119 : Node := ⟨2,([1,1,1,2,9,9,9,14,14,14,15],[4,4]),[]⟩
theorem node119_ok : checkNode node119=true := by decide +kernel
def node143 : Node := ⟨2,([1,1,2,7,7,7,9,9,15,15,15],[5,5]),[]⟩
theorem node143_ok : checkNode node143=true := by decide +kernel
def node167 : Node := ⟨2,([1,2,2,2,7,7,7,8,15,15,15],[5,4]),[]⟩
theorem node167_ok : checkNode node167=true := by decide +kernel
def node191 : Node := ⟨2,([1,2,2,7,7,9,9,14,15,15,15],[4,4]),[]⟩
theorem node191_ok : checkNode node191=true := by decide +kernel
def node215 : Node := ⟨3,([0,0,1,8,8,8,49,49,56,56,56],[6,5,5]),[]⟩
theorem node215_ok : checkNode node215=true := by decide +kernel
def node239 : Node := ⟨3,([0,1,7,7,7,7,49,50,50,50,50],[5,6,5]),[]⟩
theorem node239_ok : checkNode node239=true := by decide +kernel
def node263 : Node := ⟨3,([1,2,2,2,8,8,8,50,56,56,56],[5,6,6]),[]⟩
theorem node263_ok : checkNode node263=true := by decide +kernel
def node287 : Node := ⟨3,([1,7,7,7,7,8,8,51,51,51,51],[4,6,6]),[]⟩
theorem node287_ok : checkNode node287=true := by decide +kernel
def node311 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,56],[6,5,5]),[]⟩
theorem node311_ok : checkNode node311=true := by decide +kernel
def shard23 : List Node := [node23,node47,node71,node95,node119,node143,node167,node191,node215,node239,node263,node287,node311]
theorem shard23_ok : shard23.all checkNode=true := by
  simp only [shard23,List.all_cons,List.all_nil,node23_ok,node47_ok,node71_ok,node95_ok,node119_ok,node143_ok,node167_ok,node191_ok,node215_ok,node239_ok,node263_ok,node287_ok,node311_ok,Bool.and_self]
#print axioms shard23_ok
end Erdos539Eleven
