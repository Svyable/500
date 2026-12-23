/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node19 : Node := ⟨2,([0,0,0,0,0,1,7,8,8,8,8],[5,5]),[([0,1,1,1,1,7,49,56,56,56,56],[6,5,5]),([1,1,2,2,2,8,50,56,56,56,57],[5,5,5])]⟩
theorem node19_ok : checkNode node19=true := by decide +kernel
def node43 : Node := ⟨2,([0,0,0,0,1,7,8,8,8,8,8],[6,5]),[([1,2,2,2,8,50,56,56,56,57,57],[5,6,5])]⟩
theorem node43_ok : checkNode node43=true := by decide +kernel
def node67 : Node := ⟨2,([0,0,0,1,2,2,2,8,8,8,8],[5,6]),[]⟩
theorem node67_ok : checkNode node67=true := by decide +kernel
def node91 : Node := ⟨2,([0,1,1,1,1,1,7,7,7,7,7],[5,5]),[([0,7,7,8,8,8,49,49,50,50,50],[5,5,5])]⟩
theorem node91_ok : checkNode node91=true := by decide +kernel
def node115 : Node := ⟨2,([1,1,1,2,7,9,9,9,14,14,15],[4,4]),[]⟩
theorem node115_ok : checkNode node115=true := by decide +kernel
def node139 : Node := ⟨2,([1,1,2,2,7,8,9,14,14,15,15],[5,4]),[]⟩
theorem node139_ok : checkNode node139=true := by decide +kernel
def node163 : Node := ⟨2,([1,2,2,2,2,8,14,14,14,15,15],[4,5]),[]⟩
theorem node163_ok : checkNode node163=true := by decide +kernel
def node187 : Node := ⟨2,([1,2,2,7,7,8,9,9,14,15,15],[4,5]),[]⟩
theorem node187_ok : checkNode node187=true := by decide +kernel
def node211 : Node := ⟨3,([0,0,1,7,7,7,7,49,50,50,50],[6,6,6]),[]⟩
theorem node211_ok : checkNode node211=true := by decide +kernel
def node235 : Node := ⟨3,([0,1,1,8,8,8,49,49,56,56,56],[6,5,5]),[]⟩
theorem node235_ok : checkNode node235=true := by decide +kernel
def node259 : Node := ⟨3,([1,1,2,2,2,8,50,56,56,56,57],[5,5,6]),[]⟩
theorem node259_ok : checkNode node259=true := by decide +kernel
def node283 : Node := ⟨3,([1,2,2,2,8,50,56,56,56,57,57],[5,6,6]),[]⟩
theorem node283_ok : checkNode node283=true := by decide +kernel
def node307 : Node := ⟨3,([7,8,8,8,14,14,14,50,50,50,57],[6,5,6]),[]⟩
theorem node307_ok : checkNode node307=true := by decide +kernel
def shard19 : List Node := [node19,node43,node67,node91,node115,node139,node163,node187,node211,node235,node259,node283,node307]
theorem shard19_ok : shard19.all checkNode=true := by
  simp only [shard19,List.all_cons,List.all_nil,node19_ok,node43_ok,node67_ok,node91_ok,node115_ok,node139_ok,node163_ok,node187_ok,node211_ok,node235_ok,node259_ok,node283_ok,node307_ok,Bool.and_self]
#print axioms shard19_ok
end Erdos539Eleven
