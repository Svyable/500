/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRShard0
import TwelveRShard1
import TwelveRShard2
import TwelveRShard3
import TwelveRShard4
import TwelveRShard5
import TwelveRShard6
import TwelveRShard7
import TwelveRShard8
import TwelveRShard9
import TwelveRShard10
import TwelveRShard11
import TwelveRShard12
import TwelveRShard13
import TwelveRShard14
import TwelveRShard15
open Finset
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rnodes : List RNode := rshard0++rshard1++rshard2++rshard3++rshard4++rshard5++rshard6++rshard7++rshard8++rshard9++rshard10++rshard11++rshard12++rshard13++rshard14++rshard15
theorem rnodes_checked : rnodes.all rcheck=true := by
  simp only [rnodes,List.all_append,rshard0_ok,rshard1_ok,rshard2_ok,rshard3_ok,rshard4_ok,rshard5_ok,rshard6_ok,rshard7_ok,rshard8_ok,rshard9_ok,rshard10_ok,rshard11_ok,rshard12_ok,rshard13_ok,rshard14_ok,rshard15_ok,Bool.and_self]
theorem rlinks0 : rshard0.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks1 : rshard1.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks2 : rshard2.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks3 : rshard3.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks4 : rshard4.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks5 : rshard5.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks6 : rshard6.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks7 : rshard7.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks8 : rshard8.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks9 : rshard9.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks10 : rshard10.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks11 : rshard11.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks12 : rshard12.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks13 : rshard13.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks14 : rshard14.all (restrictedLink rnodes)=true := by decide +kernel
theorem rlinks15 : rshard15.all (restrictedLink rnodes)=true := by decide +kernel
theorem rnodes_linked : rnodes.all (restrictedLink rnodes)=true := by
  conv_lhs =>
    arg 1
    unfold rnodes
  simp only [List.all_append,rlinks0,rlinks1,rlinks2,rlinks3,rlinks4,rlinks5,rlinks6,rlinks7,rlinks8,rlinks9,rlinks10,rlinks11,rlinks12,rlinks13,rlinks14,rlinks15,Bool.and_self]
theorem rnodes_init : rootCovered rnodes=true := by decide +kernel
theorem rnodes_end : rnodes.all (fun a=>decide (a.node.depth≠3))=true := by decide +kernel
end Erdos539Twelve
