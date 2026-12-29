/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generated finite certificate shard 1; proof acceptance is by Lean kernel only.
-/
module
public import C9CollisionDemandTree
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def reqs1 : List Req := [((9,14),(11,16))]
def tree1 : RejectTree := .fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (0,1)))) (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (5,6))) (.collision (0,1)))) (.collision (5,6)))) (.collision (5,14))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (0,1))))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (0,1)))) (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (0,1)))))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))

theorem reqs1_valid : reqs1.all (reqValid C9NineFour.f1)=true := by decide +kernel

theorem tree1_checked : checkTree C9NineFour.f1 (C9NineFour.data C9NineFour.f1) reqs1 tree1
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f1))) (start (C9NineFour.data C9NineFour.f1))=true := by
  decide +kernel

#print axioms reqs1_valid
#print axioms tree1_checked

def reqs2 : List Req := [((3,12),(7,16)),((10,15),(13,17))]
def tree2 : RejectTree := .fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,9)))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (3,4))))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (0,1)))) (.collision (3,4))) (.collision (0,1))))) (.collision (0,9))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,9))) (.collision (3,4)))) (.collision (2,3))))) (.collision (3,4))) (.collision (3,4)))) (.collision (0,9))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((3,12),(7,16))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (7,8)))) (.collision (5,6))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))

theorem reqs2_valid : reqs2.all (reqValid C9NineFour.f2)=true := by decide +kernel

theorem tree2_checked : checkTree C9NineFour.f2 (C9NineFour.data C9NineFour.f2) reqs2 tree2
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f2))) (start (C9NineFour.data C9NineFour.f2))=true := by
  decide +kernel

#print axioms reqs2_valid
#print axioms tree2_checked

def reqs6 : List Req := [((9,14),(11,16))]
def tree6 : RejectTree := .skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (5,14)))) (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (4,5))))) (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (4,5)))) (.collision (4,5)))) (.collision (4,5))) (.collision (8,0))) (.collision (0,9))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (4,5)))) (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (3,4))) (.collision (3,4))))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (0,9))))) (.collision (3,4))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (8,0))) (.collision (5,14)))) (.collision (7,8))) (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (3,4)))) (.collision (3,4)))) (.collision (3,4))) (.collision (0,1))) (.collision (2,3))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (8,0))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.collision (2,3))))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (4,5)))) (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (4,5))))) (.collision (4,5))) (.collision (4,5))) (.collision (8,0))) (.collision (0,9))) (.collision (2,3)))) (.collision (3,4))) (.collision (7,8))))) (.collision (0,9))) (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,9))) (.collision (4,5))))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (3,4)))) (.collision (2,3))))) (.collision (3,4))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (5,14)))) (.collision (8,0))) (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (4,5)))) (.collision (4,5)))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (4,5)))) (.collision (8,0))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (4,5)))) (.collision (1,2))) (.collision (4,5))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (8,0))) (.collision (5,14)))) (.collision (8,0))) (.skip (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (4,5))) (.collision (3,4)))))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (8,0))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (8,0))) (.collision (4,5)))) (.collision (7,8))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (5,6)))) (.collision (5,6))) (.collision (5,6))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,14),(11,16))) (.collision (0,1))) (.collision (4,5)))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1)))))) (.collision (2,3))) (.collision (0,1)))) (.collision (6,7))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1)))

theorem reqs6_valid : reqs6.all (reqValid C9NineFour.f6)=true := by decide +kernel

theorem tree6_checked : checkTree C9NineFour.f6 (C9NineFour.data C9NineFour.f6) reqs6 tree6
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f6))) (start (C9NineFour.data C9NineFour.f6))=true := by
  decide +kernel

#print axioms reqs6_valid
#print axioms tree6_checked

def reqs11 : List Req := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((7,16),(10,13))]
def tree11 : RejectTree := .fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,9))) (.fork (.demand ((2,11),(6,15))) (.collision (5,6)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (7,8)))) (.collision (5,6))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))

theorem reqs11_valid : reqs11.all (reqValid C9NineFour.f11)=true := by decide +kernel

theorem tree11_checked : checkTree C9NineFour.f11 (C9NineFour.data C9NineFour.f11) reqs11 tree11
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f11))) (start (C9NineFour.data C9NineFour.f11))=true := by
  decide +kernel

#print axioms reqs11_valid
#print axioms tree11_checked

def reqs13 : List Req := []
def tree13 : RejectTree := .skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.localFail 2) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1)))

theorem reqs13_valid : reqs13.all (reqValid C9NineFour.f13)=true := by decide +kernel

theorem tree13_checked : checkTree C9NineFour.f13 (C9NineFour.data C9NineFour.f13) reqs13 tree13
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f13))) (start (C9NineFour.data C9NineFour.f13))=true := by
  decide +kernel

#print axioms reqs13_valid
#print axioms tree13_checked

end C9Collision
