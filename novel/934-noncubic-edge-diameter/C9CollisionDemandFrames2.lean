/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generated finite certificate shard 2; proof acceptance is by Lean kernel only.
-/
module
public import C9CollisionDemandTree
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def reqs14 : List Req := []
def tree14 : RejectTree := .fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (8,0))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.localFail 1) (.collision (6,7))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (7,8))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (8,0))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (5,6)))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (8,0))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (5,6))) (.collision (4,5)))) (.collision (0,1))) (.collision (0,9)))) (.collision (0,1))) (.collision (9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (8,0))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.localFail 1) (.collision (6,7))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1))))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (8,0))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.localFail 1) (.collision (5,6))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.localFail 1) (.collision (7,8))) (.collision (0,1))) (.collision (5,6))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (7,8))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))

theorem reqs14_valid : reqs14.all (reqValid C9NineFour.f14)=true := by decide +kernel

theorem tree14_checked : checkTree C9NineFour.f14 (C9NineFour.data C9NineFour.f14) reqs14 tree14
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f14))) (start (C9NineFour.data C9NineFour.f14))=true := by
  decide +kernel

#print axioms reqs14_valid
#print axioms tree14_checked

def reqs15 : List Req := [((2,11),(6,15)),((3,12),(7,16))]
def tree15 : RejectTree := .fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,9))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (3,4))) (.collision (3,4)))) (.collision (0,9))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (7,8)))) (.collision (5,6))) (.collision (5,6))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))

theorem reqs15_valid : reqs15.all (reqValid C9NineFour.f15)=true := by decide +kernel

theorem tree15_checked : checkTree C9NineFour.f15 (C9NineFour.data C9NineFour.f15) reqs15 tree15
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f15))) (start (C9NineFour.data C9NineFour.f15))=true := by
  decide +kernel

#print axioms reqs15_valid
#print axioms tree15_checked

def reqs21 : List Req := [((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree21 : RejectTree := .fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))

theorem reqs21_valid : reqs21.all (reqValid C9NineFour.f21)=true := by decide +kernel

theorem tree21_checked : checkTree C9NineFour.f21 (C9NineFour.data C9NineFour.f21) reqs21 tree21
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f21))) (start (C9NineFour.data C9NineFour.f21))=true := by
  decide +kernel

#print axioms reqs21_valid
#print axioms tree21_checked

def reqs23 : List Req := [((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree23 : RejectTree := .skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))

theorem reqs23_valid : reqs23.all (reqValid C9NineFour.f23)=true := by decide +kernel

theorem tree23_checked : checkTree C9NineFour.f23 (C9NineFour.data C9NineFour.f23) reqs23 tree23
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f23))) (start (C9NineFour.data C9NineFour.f23))=true := by
  decide +kernel

#print axioms reqs23_valid
#print axioms tree23_checked

def reqs30 : List Req := [((1,10),(13,16)),((6,15),(9,12))]
def tree30 : RejectTree := .skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(13,16))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.localFail 3) (.collision (7,8))) (.collision (8,0))) (.collision (5,6))) (.fork (.fork (.fork (.localFail 3) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (4,5))) (.fork (.skip (.fork (.fork (.fork (.skip (.localFail 3)) (.collision (6,7))) (.collision (5,6))) (.collision (3,4)))) (.collision (4,5))))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3))) (.collision (1,2))) (.collision (8,0))) (.collision (0,9)))) (.fork (.demand ((6,15),(9,12))) (.collision (0,9)))) (.collision (3,4))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (3,4))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))

theorem reqs30_valid : reqs30.all (reqValid C9NineFour.f30)=true := by decide +kernel

theorem tree30_checked : checkTree C9NineFour.f30 (C9NineFour.data C9NineFour.f30) reqs30 tree30
    (unorderedPairs (List.range (C9NineFour.P C9NineFour.f30))) (start (C9NineFour.data C9NineFour.f30))=true := by
  decide +kernel

#print axioms reqs30_valid
#print axioms tree30_checked

end C9Collision
