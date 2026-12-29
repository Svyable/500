/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generated witnessed t3 rejection trees; untrusted until kernel checked. -/
module
public import C9ThreeRejectTree
public import C9NineThreeFrames
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def reqs3_78 : List ThreeReq := []
def tree3_78 : ThreeRejectTree :=
  (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.localFail 3)) (.collision (6,7)))) (.collision (5,6))) (.collision (0,9)))) (.collision (9,12))) (.collision (6,7))) (.collision (6,7))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,6))) (.collision (6,7)))) (.collision (5,6))) (.collision (0,9)))) (.collision (2,3))) (.collision (6,7))) (.collision (5,6)))) (.collision (9,12))) (.fork (.fork (.fork (.fork
  (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (9,12))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,9))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,6))) (.collision (6,7)))) (.collision (5,6))) (.collision (0,9)))) (.collision (2,3))) (.collision (6,7))) (.collision (6,7))) (.collision (1,2))) (.collision (2,3))) (.collision
  (8,0))) (.collision (5,6)))) (.collision (0,9))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,4))) (.collision (0,1)))) (.collision (5,6))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))) (.collision (5,6))) (.collision (5,6))) (.collision (5,6))) (.collision (5,6)))))) (.collision (5,6)))) (.collision (0,9))) (.collision (6,7))) (.collision (0,1))) (.collision (4,5))) (.collision (6,7))) (.collision (5,6))) (.collision (5,6))) (.collision (0,9))) (.collision (1,2))))) (.collision (0,1)))
theorem reqs3_ok_78 : reqs3_78.all (threeReqValid C9NineThree.f78)=true := by decide +kernel
theorem tree3_ok_78 : checkThreeTree C9NineThree.f78 (C9NineThree.data C9NineThree.f78)
    reqs3_78 tree3_78 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f78)))
    (start (C9NineThree.data C9NineThree.f78))=true := by decide +kernel
#print axioms reqs3_ok_78
#print axioms tree3_ok_78
def reqs3_79 : List ThreeReq := []
def tree3_79 : ThreeRejectTree :=
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.fork (.fork (.leaf (.arcFail (6,7))) (.collision (5,6))) (.collision (5,6)))) (.collision (8,0)))) (.collision (9,12)))) (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.leaf (.localFail 3))) (.collision (6,7))) (.collision (5,6))) (.collision (6,7)))) (.collision (9,12))))) (.fork (.skip
  (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,6))) (.collision (6,7)))) (.collision (5,6))) (.collision (8,0)))) (.collision (2,3)))) (.collision (6,7)))) (.collision (9,12))) (.collision (8,0))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,6))) (.collision (6,7))) (.fork (.leaf (.localFail 3)) (.collision (5,6)))) (.collision (5,6))) (.collision (8,0)))) (.collision (3,4)))) (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.leaf (.arcFail (3,6)))) (.collision (6,7))) (.collision (0,1))) (.collision (6,7)))) (.collision (0,1))))) (.fork (.skip (.skip (.skip (.fork (.skip (.skip (.fork
  (.leaf (.arcFail (3,6))) (.collision (6,7))))) (.collision (1,2)))))) (.collision (0,1)))) (.collision (9,12))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (6,7))) (.collision (5,6)))) (.collision (8,0))) (.collision (7,8)))) (.collision (6,7))) (.collision (5,6)))) (.collision (8,0))) (.collision (7,8))) (.collision (0,1)))) (.collision (6,7))) (.collision (0,1))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (0,6))) (.collision (5,6))) (.collision (4,5))) (.collision (4,5)))
  (.collision (8,0)))) (.collision (3,4)))) (.collision (5,6))) (.collision (3,4))) (.collision (3,4))) (.collision (8,0))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (4,5))) (.collision (4,5)))) (.collision (3,4))) (.collision (4,5)))) (.collision (4,5))) (.collision (4,5)))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))))))) (.collision (0,1))) (.collision (0,1))))))
theorem reqs3_ok_79 : reqs3_79.all (threeReqValid C9NineThree.f79)=true := by decide +kernel
theorem tree3_ok_79 : checkThreeTree C9NineThree.f79 (C9NineThree.data C9NineThree.f79)
    reqs3_79 tree3_79 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f79)))
    (start (C9NineThree.data C9NineThree.f79))=true := by decide +kernel
#print axioms reqs3_ok_79
#print axioms tree3_ok_79
def reqs3_80 : List ThreeReq := [((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_80 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_80 : reqs3_80.all (threeReqValid C9NineThree.f80)=true := by decide +kernel
theorem tree3_ok_80 : checkThreeTree C9NineThree.f80 (C9NineThree.data C9NineThree.f80)
    reqs3_80 tree3_80 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f80)))
    (start (C9NineThree.data C9NineThree.f80))=true := by decide +kernel
#print axioms reqs3_ok_80
#print axioms tree3_ok_80
def reqs3_81 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_81 : ThreeRejectTree :=
  (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_81 : reqs3_81.all (threeReqValid C9NineThree.f81)=true := by decide +kernel
theorem tree3_ok_81 : checkThreeTree C9NineThree.f81 (C9NineThree.data C9NineThree.f81)
    reqs3_81 tree3_81 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f81)))
    (start (C9NineThree.data C9NineThree.f81))=true := by decide +kernel
#print axioms reqs3_ok_81
#print axioms tree3_ok_81
def reqs3_82 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_82 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_82 : reqs3_82.all (threeReqValid C9NineThree.f82)=true := by decide +kernel
theorem tree3_ok_82 : checkThreeTree C9NineThree.f82 (C9NineThree.data C9NineThree.f82)
    reqs3_82 tree3_82 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f82)))
    (start (C9NineThree.data C9NineThree.f82))=true := by decide +kernel
#print axioms reqs3_ok_82
#print axioms tree3_ok_82
def reqs3_83 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_83 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (8,0))))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (5,14))))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))))) (.collision (8,0))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_83 : reqs3_83.all (threeReqValid C9NineThree.f83)=true := by decide +kernel
theorem tree3_ok_83 : checkThreeTree C9NineThree.f83 (C9NineThree.data C9NineThree.f83)
    reqs3_83 tree3_83 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f83)))
    (start (C9NineThree.data C9NineThree.f83))=true := by decide +kernel
#print axioms reqs3_ok_83
#print axioms tree3_ok_83
def reqs3_84 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((7,16),(10,13))]
def tree3_84 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_84 : reqs3_84.all (threeReqValid C9NineThree.f84)=true := by decide +kernel
theorem tree3_ok_84 : checkThreeTree C9NineThree.f84 (C9NineThree.data C9NineThree.f84)
    reqs3_84 tree3_84 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f84)))
    (start (C9NineThree.data C9NineThree.f84))=true := by decide +kernel
#print axioms reqs3_ok_84
#print axioms tree3_ok_84
def reqs3_85 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((7,16),(10,13))]
def tree3_85 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((1,10),(6,15))) (.collision (0,1)))) (.collision (8,0))) (.collision (6,7))) (.collision (6,15))) (.collision (18,9)))) (.collision (0,1)))))
theorem reqs3_ok_85 : reqs3_85.all (threeReqValid C9NineThree.f85)=true := by decide +kernel
theorem tree3_ok_85 : checkThreeTree C9NineThree.f85 (C9NineThree.data C9NineThree.f85)
    reqs3_85 tree3_85 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f85)))
    (start (C9NineThree.data C9NineThree.f85))=true := by decide +kernel
#print axioms reqs3_ok_85
#print axioms tree3_ok_85
def reqs3_86 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16))]
def tree3_86 : ThreeRejectTree :=
  (.collision (6,7))
theorem reqs3_ok_86 : reqs3_86.all (threeReqValid C9NineThree.f86)=true := by decide +kernel
theorem tree3_ok_86 : checkThreeTree C9NineThree.f86 (C9NineThree.data C9NineThree.f86)
    reqs3_86 tree3_86 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f86)))
    (start (C9NineThree.data C9NineThree.f86))=true := by decide +kernel
#print axioms reqs3_ok_86
#print axioms tree3_ok_86
def reqs3_87 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((2,11),(14,17)),((7,16),(10,13))]
def tree3_87 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2))) (.collision (7,8))) (.collision (6,7))) (.collision (0,9))) (.collision (3,4)))) (.collision (0,1)))))
theorem reqs3_ok_87 : reqs3_87.all (threeReqValid C9NineThree.f87)=true := by decide +kernel
theorem tree3_ok_87 : checkThreeTree C9NineThree.f87 (C9NineThree.data C9NineThree.f87)
    reqs3_87 tree3_87 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f87)))
    (start (C9NineThree.data C9NineThree.f87))=true := by decide +kernel
#print axioms reqs3_ok_87
#print axioms tree3_ok_87
def reqs3_88 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_88 : ThreeRejectTree :=
  (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((7,16),(10,13))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1)))
theorem reqs3_ok_88 : reqs3_88.all (threeReqValid C9NineThree.f88)=true := by decide +kernel
theorem tree3_ok_88 : checkThreeTree C9NineThree.f88 (C9NineThree.data C9NineThree.f88)
    reqs3_88 tree3_88 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f88)))
    (start (C9NineThree.data C9NineThree.f88))=true := by decide +kernel
#print axioms reqs3_ok_88
#print axioms tree3_ok_88
def reqs3_89 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_89 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((7,16),(10,13))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (7,8)))) (.skip (.skip (.fork (.fork (.fork (.demand ((7,16),(10,13))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (6,7))) (.collision (7,8))) (.collision (0,1)))) (.collision (0,1)))))
theorem reqs3_ok_89 : reqs3_89.all (threeReqValid C9NineThree.f89)=true := by decide +kernel
theorem tree3_ok_89 : checkThreeTree C9NineThree.f89 (C9NineThree.data C9NineThree.f89)
    reqs3_89 tree3_89 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f89)))
    (start (C9NineThree.data C9NineThree.f89))=true := by decide +kernel
#print axioms reqs3_ok_89
#print axioms tree3_ok_89
def reqs3_90 : List ThreeReq := [((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_90 : ThreeRejectTree :=
  (.collision (6,7))
theorem reqs3_ok_90 : reqs3_90.all (threeReqValid C9NineThree.f90)=true := by decide +kernel
theorem tree3_ok_90 : checkThreeTree C9NineThree.f90 (C9NineThree.data C9NineThree.f90)
    reqs3_90 tree3_90 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f90)))
    (start (C9NineThree.data C9NineThree.f90))=true := by decide +kernel
#print axioms reqs3_ok_90
#print axioms tree3_ok_90
def reqs3_91 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_91 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_91 : reqs3_91.all (threeReqValid C9NineThree.f91)=true := by decide +kernel
theorem tree3_ok_91 : checkThreeTree C9NineThree.f91 (C9NineThree.data C9NineThree.f91)
    reqs3_91 tree3_91 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f91)))
    (start (C9NineThree.data C9NineThree.f91))=true := by decide +kernel
#print axioms reqs3_ok_91
#print axioms tree3_ok_91
def reqs3_92 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_92 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_92 : reqs3_92.all (threeReqValid C9NineThree.f92)=true := by decide +kernel
theorem tree3_ok_92 : checkThreeTree C9NineThree.f92 (C9NineThree.data C9NineThree.f92)
    reqs3_92 tree3_92 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f92)))
    (start (C9NineThree.data C9NineThree.f92))=true := by decide +kernel
#print axioms reqs3_ok_92
#print axioms tree3_ok_92
def reqs3_93 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_93 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_93 : reqs3_93.all (threeReqValid C9NineThree.f93)=true := by decide +kernel
theorem tree3_ok_93 : checkThreeTree C9NineThree.f93 (C9NineThree.data C9NineThree.f93)
    reqs3_93 tree3_93 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f93)))
    (start (C9NineThree.data C9NineThree.f93))=true := by decide +kernel
#print axioms reqs3_ok_93
#print axioms tree3_ok_93
def reqs3_94 : List ThreeReq := [((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_94 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_94 : reqs3_94.all (threeReqValid C9NineThree.f94)=true := by decide +kernel
theorem tree3_ok_94 : checkThreeTree C9NineThree.f94 (C9NineThree.data C9NineThree.f94)
    reqs3_94 tree3_94 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f94)))
    (start (C9NineThree.data C9NineThree.f94))=true := by decide +kernel
#print axioms reqs3_ok_94
#print axioms tree3_ok_94
def reqs3_95 : List ThreeReq := [((2,11),(7,16)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_95 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (1,2))))) (.collision (4,5))))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_95 : reqs3_95.all (threeReqValid C9NineThree.f95)=true := by decide +kernel
theorem tree3_ok_95 : checkThreeTree C9NineThree.f95 (C9NineThree.data C9NineThree.f95)
    reqs3_95 tree3_95 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f95)))
    (start (C9NineThree.data C9NineThree.f95))=true := by decide +kernel
#print axioms reqs3_ok_95
#print axioms tree3_ok_95
def reqs3_96 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_96 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (4,13)))) (.fork (.fork
  (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (4,13)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))
  (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (4,13)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.collision (8,0)))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.demand
  ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2))) (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2)))))) (.collision (1,2))) (.collision (1,2))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,10)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.fork (.demand ((2,11),(6,15))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.skip (.skip (.demand ((3,12),(7,16))))) (.collision (1,2)))
  (.collision (0,1))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (1,10)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))) (.skip (.fork (.fork (.fork
  (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (0,1)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (0,1))))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.skip (.demand ((2,11),(6,15))))) (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision
  (0,1))) (.collision (0,1))) (.collision (0,1)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,10))) (.fork (.demand ((2,11),(6,15))) (.collision (1,10)))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,10))) (.collision (4,13))))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.skip (.demand ((2,11),(6,15)))))
  (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision
  (8,0))) (.collision (1,2)))))) (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2))))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (7,8)))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.collision (8,0))) (.collision (1,2))) (.collision (1,2)))) (.collision (7,8))) (.collision (8,0)))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,2))))) (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2)))
  (.collision (1,2))) (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.skip (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.collision
  (1,2))) (.collision (1,2))) (.collision (7,8)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2))) (.collision (6,7))))) (.collision (1,2))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))))))
  (.collision (1,2))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (7,8))))) (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (0,1))))))) (.collision (1,2))) (.collision (1,2))))) (.collision (5,6)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.skip (.skip (.skip (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (1,10))) (.collision (0,1))) (.collision (1,10))))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))))
  (.collision (2,3)))) (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (2,3))) (.collision (7,8)))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2))) (.collision (7,8))))) (.collision (1,2))) (.collision
  (1,2))) (.collision (1,2)))))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (2,3))) (.collision (8,0))) (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (6,7)))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (0,1))))) (.collision (2,3)))))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2))) (.collision (1,2))))) (.collision (5,6)))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision
  (1,2)))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,10)))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,10))) (.collision (0,1))))) (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))))))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15)))
  (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (0,1)))) (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,10))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.skip (.fork (.skip (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))) (.collision (1,10)))) (.collision (0,1)))) (.collision (1,2)))))))) (.collision (2,3)))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork
  (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))))))) (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,10))) (.fork (.demand ((2,11),(6,15))) (.collision (1,10)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,10))) (.fork (.demand ((2,11),(6,15))) (.collision (1,10)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,10)))
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,10))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,10))) (.collision (8,17))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.fork (.demand ((2,11),(6,15))) (.collision (6,15)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15)))
  (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.fork (.demand ((2,11),(6,15))) (.collision (6,15)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (6,15)))) (.collision (1,10)))) (.collision (1,2))) (.collision (7,8)))) (.collision (6,7))) (.skip (.skip (.skip (.fork (.skip (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (6,7)))) (.collision (1,2))) (.collision (1,2))) (.collision (7,8))) (.collision (0,1))) (.collision (6,7))) (.collision (6,7))) (.collision (1,10)))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (5,14))))) (.collision (1,2))) (.collision (1,10))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.fork
  (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.skip (.fork (.demand ((2,11),(14,17))) (.collision (5,14))))) (.collision (1,2))) (.collision (1,10))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,10))) (.collision (1,2))) (.collision (1,10))) (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (6,15)))) (.collision (0,1))) (.collision (1,10))))
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (5,14)))) (.collision (5,6))) (.collision (1,2))) (.collision (4,5))) (.collision (2,3)))) (.collision (0,1)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork
  (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,10))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(6,15))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))
theorem reqs3_ok_96 : reqs3_96.all (threeReqValid C9NineThree.f96)=true := by decide +kernel
theorem tree3_ok_96 : checkThreeTree C9NineThree.f96 (C9NineThree.data C9NineThree.f96)
    reqs3_96 tree3_96 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f96)))
    (start (C9NineThree.data C9NineThree.f96))=true := by decide +kernel
#print axioms reqs3_ok_96
#print axioms tree3_ok_96
def reqs3_97 : List ThreeReq := [((2,11),(6,15)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_97 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_97 : reqs3_97.all (threeReqValid C9NineThree.f97)=true := by decide +kernel
theorem tree3_ok_97 : checkThreeTree C9NineThree.f97 (C9NineThree.data C9NineThree.f97)
    reqs3_97 tree3_97 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f97)))
    (start (C9NineThree.data C9NineThree.f97))=true := by decide +kernel
#print axioms reqs3_ok_97
#print axioms tree3_ok_97
def reqs3_98 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((7,16),(10,13))]
def tree3_98 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))) (.skip (.fork (.demand ((2,11),(6,15))) (.collision (1,2)))))) (.collision (5,6))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,10))) (.collision (6,15))) (.collision (4,5)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_98 : reqs3_98.all (threeReqValid C9NineThree.f98)=true := by decide +kernel
theorem tree3_ok_98 : checkThreeTree C9NineThree.f98 (C9NineThree.data C9NineThree.f98)
    reqs3_98 tree3_98 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f98)))
    (start (C9NineThree.data C9NineThree.f98))=true := by decide +kernel
#print axioms reqs3_ok_98
#print axioms tree3_ok_98
def reqs3_99 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_99 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3))))) (.collision (7,8))) (.skip (.skip (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2))))))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((7,16),(10,13))) (.collision (0,1))))) (.collision (0,1))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3))))) (.collision (5,6)))
  (.collision (5,6))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_99 : reqs3_99.all (threeReqValid C9NineThree.f99)=true := by decide +kernel
theorem tree3_ok_99 : checkThreeTree C9NineThree.f99 (C9NineThree.data C9NineThree.f99)
    reqs3_99 tree3_99 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f99)))
    (start (C9NineThree.data C9NineThree.f99))=true := by decide +kernel
#print axioms reqs3_ok_99
#print axioms tree3_ok_99
def threeShard5 : List C9NineThree.Frame := [C9NineThree.f78,C9NineThree.f79,C9NineThree.f80,C9NineThree.f81,C9NineThree.f82,C9NineThree.f83,C9NineThree.f84,C9NineThree.f85,C9NineThree.f86,C9NineThree.f87,C9NineThree.f88,C9NineThree.f89,C9NineThree.f90,C9NineThree.f91,C9NineThree.f92,C9NineThree.f93,C9NineThree.f94,C9NineThree.f95,C9NineThree.f96,C9NineThree.f97,C9NineThree.f98,C9NineThree.f99]
theorem certThreeShard5 (f : C9NineThree.Frame) (h : f∈threeShard5) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_78,tree3_78,reqs3_ok_78,tree3_ok_78⟩
  · subst f; exact ⟨reqs3_79,tree3_79,reqs3_ok_79,tree3_ok_79⟩
  · subst f; exact ⟨reqs3_80,tree3_80,reqs3_ok_80,tree3_ok_80⟩
  · subst f; exact ⟨reqs3_81,tree3_81,reqs3_ok_81,tree3_ok_81⟩
  · subst f; exact ⟨reqs3_82,tree3_82,reqs3_ok_82,tree3_ok_82⟩
  · subst f; exact ⟨reqs3_83,tree3_83,reqs3_ok_83,tree3_ok_83⟩
  · subst f; exact ⟨reqs3_84,tree3_84,reqs3_ok_84,tree3_ok_84⟩
  · subst f; exact ⟨reqs3_85,tree3_85,reqs3_ok_85,tree3_ok_85⟩
  · subst f; exact ⟨reqs3_86,tree3_86,reqs3_ok_86,tree3_ok_86⟩
  · subst f; exact ⟨reqs3_87,tree3_87,reqs3_ok_87,tree3_ok_87⟩
  · subst f; exact ⟨reqs3_88,tree3_88,reqs3_ok_88,tree3_ok_88⟩
  · subst f; exact ⟨reqs3_89,tree3_89,reqs3_ok_89,tree3_ok_89⟩
  · subst f; exact ⟨reqs3_90,tree3_90,reqs3_ok_90,tree3_ok_90⟩
  · subst f; exact ⟨reqs3_91,tree3_91,reqs3_ok_91,tree3_ok_91⟩
  · subst f; exact ⟨reqs3_92,tree3_92,reqs3_ok_92,tree3_ok_92⟩
  · subst f; exact ⟨reqs3_93,tree3_93,reqs3_ok_93,tree3_ok_93⟩
  · subst f; exact ⟨reqs3_94,tree3_94,reqs3_ok_94,tree3_ok_94⟩
  · subst f; exact ⟨reqs3_95,tree3_95,reqs3_ok_95,tree3_ok_95⟩
  · subst f; exact ⟨reqs3_96,tree3_96,reqs3_ok_96,tree3_ok_96⟩
  · subst f; exact ⟨reqs3_97,tree3_97,reqs3_ok_97,tree3_ok_97⟩
  · subst f; exact ⟨reqs3_98,tree3_98,reqs3_ok_98,tree3_ok_98⟩
  · subst f; exact ⟨reqs3_99,tree3_99,reqs3_ok_99,tree3_ok_99⟩
#print axioms certThreeShard5
end C9Collision
