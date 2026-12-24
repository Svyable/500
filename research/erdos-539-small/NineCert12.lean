/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node12 : Node := ⟨1,([0,0,1,1,1,2,2,3,3],[4]),[]⟩
theorem node12_ok : checkNode node12=true := by decide +kernel
def node36 : Node := ⟨2,([0,0,0,1,1,6,7,7,7],[5,5]),[]⟩
theorem node36_ok : checkNode node36=true := by decide +kernel
def node60 : Node := ⟨2,([0,0,1,1,6,6,7,7,7],[5,5]),[]⟩
theorem node60_ok : checkNode node60=true := by decide +kernel
def node84 : Node := ⟨2,([0,1,1,1,6,6,6,6,6],[5,5]),[]⟩
theorem node84_ok : checkNode node84=true := by decide +kernel
def node108 : Node := ⟨2,([0,1,2,2,2,6,6,7,7],[3,5]),[]⟩
theorem node108_ok : checkNode node108=true := by decide +kernel
def node132 : Node := ⟨2,([1,1,2,2,2,6,6,6,7],[3,5]),[]⟩
theorem node132_ok : checkNode node132=true := by decide +kernel
def node156 : Node := ⟨2,([1,1,2,6,6,7,8,12,13],[4,4]),[]⟩
theorem node156_ok : checkNode node156=true := by decide +kernel
def node180 : Node := ⟨2,([1,2,2,2,6,6,7,7,12],[5,4]),[]⟩
theorem node180_ok : checkNode node180=true := by decide +kernel
def node204 : Node := ⟨2,([1,2,2,6,7,7,12,12,13],[4,3]),[]⟩
theorem node204_ok : checkNode node204=true := by decide +kernel
def node228 : Node := ⟨2,([1,6,6,7,7,12,12,12,13],[5,4]),[]⟩
theorem node228_ok : checkNode node228=true := by decide +kernel
def node252 : Node := ⟨2,([2,3,3,4,4,6,7,7,8],[3,5]),[]⟩
theorem node252_ok : checkNode node252=true := by decide +kernel
def node276 : Node := ⟨2,([3,4,4,6,6,7,7,8,9],[3,5]),[]⟩
theorem node276_ok : checkNode node276=true := by decide +kernel
def node300 : Node := ⟨3,([0,6,6,7,7,7,36,36,36],[5,5,5]),[]⟩
theorem node300_ok : checkNode node300=true := by decide +kernel
def shard12 : List Node := [node12,node36,node60,node84,node108,node132,node156,node180,node204,node228,node252,node276,node300]
theorem shard12_ok : shard12.all checkNode=true := by
  simp only [shard12,List.all_cons,List.all_nil,node12_ok,node36_ok,node60_ok,node84_ok,node108_ok,node132_ok,node156_ok,node180_ok,node204_ok,node228_ok,node252_ok,node276_ok,node300_ok,Bool.and_self]
#print axioms shard12_ok
end Erdos539Nine
