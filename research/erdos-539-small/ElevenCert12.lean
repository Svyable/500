/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node12 : Node := ⟨1,([0,0,0,1,1,1,2,2,3,3,3],[5]),[]⟩
theorem node12_ok : checkNode node12=true := by decide +kernel
def node36 : Node := ⟨2,([0,0,0,0,1,7,7,7,8,8,8],[6,6]),[([1,2,2,2,8,50,50,50,56,56,56],[5,6,6])]⟩
theorem node36_ok : checkNode node36=true := by decide +kernel
def node60 : Node := ⟨2,([0,0,0,1,1,7,7,8,8,8,8],[5,5]),[]⟩
theorem node60_ok : checkNode node60=true := by decide +kernel
def node84 : Node := ⟨2,([0,0,0,2,2,2,7,8,8,8,8],[4,6]),[]⟩
theorem node84_ok : checkNode node84=true := by decide +kernel
def node108 : Node := ⟨2,([1,1,1,2,2,2,7,7,7,8,8],[5,6]),[([7,7,8,14,14,14,50,50,50,56,56],[6,5,6]),([7,7,8,14,14,14,50,50,50,56,57],[5,5,6]),([7,7,8,14,14,14,50,50,50,56,57],[6,5,6]),([7,8,8,14,14,14,50,50,50,56,56],[5,5,6]),([7,8,8,14,14,14,50,50,50,56,56],[6,5,6]),([7,8,8,14,14,14,50,50,50,56,57],[5,5,6]),([7,8,8,14,14,14,50,50,50,56,57],[6,5,6])]⟩
theorem node108_ok : checkNode node108=true := by decide +kernel
def node132 : Node := ⟨2,([1,1,2,2,7,7,7,9,15,15,15],[5,4]),[]⟩
theorem node132_ok : checkNode node132=true := by decide +kernel
def node156 : Node := ⟨2,([1,2,2,2,2,2,7,7,7,7,7],[5,5]),[]⟩
theorem node156_ok : checkNode node156=true := by decide +kernel
def node180 : Node := ⟨2,([1,2,2,7,7,7,8,9,14,15,15],[4,5]),[]⟩
theorem node180_ok : checkNode node180=true := by decide +kernel
def node204 : Node := ⟨2,([2,3,3,3,8,8,9,14,14,14,15],[5,4]),[]⟩
theorem node204_ok : checkNode node204=true := by decide +kernel
def node228 : Node := ⟨3,([0,1,1,7,7,50,50,50,56,56,56],[5,6,5]),[]⟩
theorem node228_ok : checkNode node228=true := by decide +kernel
def node252 : Node := ⟨3,([0,7,7,8,8,8,49,49,50,50,50],[5,6,6]),[]⟩
theorem node252_ok : checkNode node252=true := by decide +kernel
def node276 : Node := ⟨3,([1,2,2,2,8,50,50,56,56,56,57],[5,5,5]),[]⟩
theorem node276_ok : checkNode node276=true := by decide +kernel
def node300 : Node := ⟨3,([7,7,8,14,14,14,50,50,50,56,56],[6,5,6]),[]⟩
theorem node300_ok : checkNode node300=true := by decide +kernel
def node324 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,57,57],[5,5,6]),[]⟩
theorem node324_ok : checkNode node324=true := by decide +kernel
def shard12 : List Node := [node12,node36,node60,node84,node108,node132,node156,node180,node204,node228,node252,node276,node300,node324]
theorem shard12_ok : shard12.all checkNode=true := by
  simp only [shard12,List.all_cons,List.all_nil,node12_ok,node36_ok,node60_ok,node84_ok,node108_ok,node132_ok,node156_ok,node180_ok,node204_ok,node228_ok,node252_ok,node276_ok,node300_ok,node324_ok,Bool.and_self]
#print axioms shard12_ok
end Erdos539Eleven
