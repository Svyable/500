/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node23 : Node := ⟨2,([0,0,0,0,1,1,7,7,7],[5,5]),[([0,1,1,1,6,6,42,42,42],[5,5,5])]⟩
theorem node23_ok : checkNode node23=true := by decide +kernel
def node47 : Node := ⟨2,([0,0,1,1,1,1,6,6,7],[5,5]),[]⟩
theorem node47_ok : checkNode node47=true := by decide +kernel
def node71 : Node := ⟨2,([0,0,1,6,6,7,7,12,12],[5,4]),[]⟩
theorem node71_ok : checkNode node71=true := by decide +kernel
def node95 : Node := ⟨2,([0,1,1,2,2,6,6,7,7],[4,5]),[]⟩
theorem node95_ok : checkNode node95=true := by decide +kernel
def node119 : Node := ⟨2,([1,1,1,2,2,2,6,6,7],[4,5]),[]⟩
theorem node119_ok : checkNode node119=true := by decide +kernel
def node143 : Node := ⟨2,([1,1,2,2,6,6,7,8,13],[4,4]),[]⟩
theorem node143_ok : checkNode node143=true := by decide +kernel
def node167 : Node := ⟨2,([1,1,2,6,7,8,12,12,13],[4,3]),[]⟩
theorem node167_ok : checkNode node167=true := by decide +kernel
def node191 : Node := ⟨2,([1,2,2,6,6,6,7,7,7],[4,5]),[]⟩
theorem node191_ok : checkNode node191=true := by decide +kernel
def node215 : Node := ⟨2,([1,2,6,6,7,7,12,12,13],[4,4]),[]⟩
theorem node215_ok : checkNode node215=true := by decide +kernel
def node239 : Node := ⟨2,([2,2,3,3,4,4,6,7,7],[3,5]),[]⟩
theorem node239_ok : checkNode node239=true := by decide +kernel
def node263 : Node := ⟨2,([2,6,7,7,8,12,12,13,13],[4,4]),[]⟩
theorem node263_ok : checkNode node263=true := by decide +kernel
def node287 : Node := ⟨3,([0,1,1,1,6,6,42,42,42],[5,5,5]),[]⟩
theorem node287_ok : checkNode node287=true := by decide +kernel
def shard23 : List Node := [node23,node47,node71,node95,node119,node143,node167,node191,node215,node239,node263,node287]
theorem shard23_ok : shard23.all checkNode=true := by
  simp only [shard23,List.all_cons,List.all_nil,node23_ok,node47_ok,node71_ok,node95_ok,node119_ok,node143_ok,node167_ok,node191_ok,node215_ok,node239_ok,node263_ok,node287_ok,Bool.and_self]
#print axioms shard23_ok
end Erdos539Nine
