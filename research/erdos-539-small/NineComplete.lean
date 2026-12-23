/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineFinish
import NineCert0
import NineCert1
import NineCert2
import NineCert3
import NineCert4
import NineCert5
import NineCert6
import NineCert7
import NineCert8
import NineCert9
import NineCert10
import NineCert11
import NineCert12
import NineCert13
import NineCert14
import NineCert15
import NineCert16
import NineCert17
import NineCert18
import NineCert19
import NineCert20
import NineCert21
import NineCert22
import NineCert23
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Nine
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def nodes : List Node := shard0++shard1++shard2++shard3++shard4++shard5++shard6++shard7++shard8++shard9++shard10++shard11++shard12++shard13++shard14++shard15++shard16++shard17++shard18++shard19++shard20++shard21++shard22++shard23
theorem nodes_checked : nodes.all checkNode=true := by
  simp only [nodes,List.all_append,shard0_ok,shard1_ok,shard2_ok,shard3_ok,shard4_ok,shard5_ok,shard6_ok,shard7_ok,shard8_ok,shard9_ok,shard10_ok,shard11_ok,shard12_ok,shard13_ok,shard14_ok,shard15_ok,shard16_ok,shard17_ok,shard18_ok,shard19_ok,shard20_ok,shard21_ok,shard22_ok,shard23_ok,Bool.and_self]
theorem links0 : shard0.all (checkLink nodes)=true := by decide +kernel
theorem links1 : shard1.all (checkLink nodes)=true := by decide +kernel
theorem links2 : shard2.all (checkLink nodes)=true := by decide +kernel
theorem links3 : shard3.all (checkLink nodes)=true := by decide +kernel
theorem links4 : shard4.all (checkLink nodes)=true := by decide +kernel
theorem links5 : shard5.all (checkLink nodes)=true := by decide +kernel
theorem links6 : shard6.all (checkLink nodes)=true := by decide +kernel
theorem links7 : shard7.all (checkLink nodes)=true := by decide +kernel
theorem links8 : shard8.all (checkLink nodes)=true := by decide +kernel
theorem links9 : shard9.all (checkLink nodes)=true := by decide +kernel
theorem links10 : shard10.all (checkLink nodes)=true := by decide +kernel
theorem links11 : shard11.all (checkLink nodes)=true := by decide +kernel
theorem links12 : shard12.all (checkLink nodes)=true := by decide +kernel
theorem links13 : shard13.all (checkLink nodes)=true := by decide +kernel
theorem links14 : shard14.all (checkLink nodes)=true := by decide +kernel
theorem links15 : shard15.all (checkLink nodes)=true := by decide +kernel
theorem links16 : shard16.all (checkLink nodes)=true := by decide +kernel
theorem links17 : shard17.all (checkLink nodes)=true := by decide +kernel
theorem links18 : shard18.all (checkLink nodes)=true := by decide +kernel
theorem links19 : shard19.all (checkLink nodes)=true := by decide +kernel
theorem links20 : shard20.all (checkLink nodes)=true := by decide +kernel
theorem links21 : shard21.all (checkLink nodes)=true := by decide +kernel
theorem links22 : shard22.all (checkLink nodes)=true := by decide +kernel
theorem links23 : shard23.all (checkLink nodes)=true := by decide +kernel
theorem nodes_linked : nodes.all (checkLink nodes)=true := by
  conv_lhs =>
    arg 1
    unfold nodes
  simp only [List.all_append,links0,links1,links2,links3,links4,links5,links6,links7,links8,links9,links10,links11,links12,links13,links14,links15,links16,links17,links18,links19,links20,links21,links22,links23,Bool.and_self]
theorem nodes_init : nodes.any (fun a=>decide (a.depth=0 ∧ a.state=initial))=true := by decide +kernel
theorem nodes_end : nodes.all (fun a=>decide (a.depth≠5))=true := by decide +kernel
theorem nine_shadow_bound {ι : Type*} (F : Finset (V ι)) (hF : F.card=9) : 8≤(shadow F).card := nine_from_certificate nodes nodes_checked nodes_linked nodes_init nodes_end F hF
theorem nine_exact_positive : IsLeast {q : ℕ | ∃ A : Finset ℕ,(∀ a∈A,0<a) ∧ A.card=9 ∧ (cofactorSet A).card=q} 8 := by
  refine ⟨attainable_nine,?_⟩
  rintro q ⟨A,hp,hA,rfl⟩
  exact nine_positive_from_bound nine_shadow_bound A hp hA
theorem nine_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ,A.card=9 ∧ (cofactorSet A).card=q} 8 := by
  obtain ⟨A,_,hA,hQ⟩ := attainable_nine
  refine ⟨⟨A,hA,hQ⟩,?_⟩
  rintro q ⟨B,hB,rfl⟩
  exact nine_zero_from_bound nine_shadow_bound B hB
#print axioms nine_shadow_bound
#print axioms nine_exact_positive
#print axioms nine_exact
end Erdos539Nine
