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
def reqs3_100 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_100 : ThreeRejectTree :=
  (.collision (3,12))
theorem reqs3_ok_100 : reqs3_100.all (threeReqValid C9NineThree.f100)=true := by decide +kernel
theorem tree3_ok_100 : checkThreeTree C9NineThree.f100 (C9NineThree.data C9NineThree.f100)
    reqs3_100 tree3_100 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f100)))
    (start (C9NineThree.data C9NineThree.f100))=true := by decide +kernel
#print axioms reqs3_ok_100
#print axioms tree3_ok_100
def reqs3_101 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_101 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (1,2)))) (.collision (0,1)))) (.collision (6,7))) (.collision (4,13))) (.collision (1,2)))) (.collision (0,1)))) (.collision (1,10)))) (.collision (4,5))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_101 : reqs3_101.all (threeReqValid C9NineThree.f101)=true := by decide +kernel
theorem tree3_ok_101 : checkThreeTree C9NineThree.f101 (C9NineThree.data C9NineThree.f101)
    reqs3_101 tree3_101 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f101)))
    (start (C9NineThree.data C9NineThree.f101))=true := by decide +kernel
#print axioms reqs3_ok_101
#print axioms tree3_ok_101
def reqs3_102 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_102 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (5,6)))) (.collision (7,8))) (.collision (7,8))) (.collision (5,6))) (.collision (4,13))) (.collision (2,3)))) (.collision (7,16)))) (.collision (5,6))))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (1,2))) (.collision (0,1))) (.collision (4,5))) (.collision (1,2)))
theorem reqs3_ok_102 : reqs3_102.all (threeReqValid C9NineThree.f102)=true := by decide +kernel
theorem tree3_ok_102 : checkThreeTree C9NineThree.f102 (C9NineThree.data C9NineThree.f102)
    reqs3_102 tree3_102 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f102)))
    (start (C9NineThree.data C9NineThree.f102))=true := by decide +kernel
#print axioms reqs3_ok_102
#print axioms tree3_ok_102
def reqs3_103 : List ThreeReq := [((2,11),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_103 : ThreeRejectTree :=
  (.collision (6,15))
theorem reqs3_ok_103 : reqs3_103.all (threeReqValid C9NineThree.f103)=true := by decide +kernel
theorem tree3_ok_103 : checkThreeTree C9NineThree.f103 (C9NineThree.data C9NineThree.f103)
    reqs3_103 tree3_103 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f103)))
    (start (C9NineThree.data C9NineThree.f103))=true := by decide +kernel
#print axioms reqs3_ok_103
#print axioms tree3_ok_103
def reqs3_104 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_104 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_104 : reqs3_104.all (threeReqValid C9NineThree.f104)=true := by decide +kernel
theorem tree3_ok_104 : checkThreeTree C9NineThree.f104 (C9NineThree.data C9NineThree.f104)
    reqs3_104 tree3_104 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f104)))
    (start (C9NineThree.data C9NineThree.f104))=true := by decide +kernel
#print axioms reqs3_ok_104
#print axioms tree3_ok_104
def reqs3_105 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((2,11),(14,17)),((6,15),(9,12))]
def tree3_105 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (7,16))) (.collision (1,10)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_105 : reqs3_105.all (threeReqValid C9NineThree.f105)=true := by decide +kernel
theorem tree3_ok_105 : checkThreeTree C9NineThree.f105 (C9NineThree.data C9NineThree.f105)
    reqs3_105 tree3_105 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f105)))
    (start (C9NineThree.data C9NineThree.f105))=true := by decide +kernel
#print axioms reqs3_ok_105
#print axioms tree3_ok_105
def reqs3_106 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_106 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_106 : reqs3_106.all (threeReqValid C9NineThree.f106)=true := by decide +kernel
theorem tree3_ok_106 : checkThreeTree C9NineThree.f106 (C9NineThree.data C9NineThree.f106)
    reqs3_106 tree3_106 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f106)))
    (start (C9NineThree.data C9NineThree.f106))=true := by decide +kernel
#print axioms reqs3_ok_106
#print axioms tree3_ok_106
def reqs3_107 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_107 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_107 : reqs3_107.all (threeReqValid C9NineThree.f107)=true := by decide +kernel
theorem tree3_ok_107 : checkThreeTree C9NineThree.f107 (C9NineThree.data C9NineThree.f107)
    reqs3_107 tree3_107 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f107)))
    (start (C9NineThree.data C9NineThree.f107))=true := by decide +kernel
#print axioms reqs3_ok_107
#print axioms tree3_ok_107
def reqs3_108 : List ThreeReq := [((1,10),(6,15)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_108 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_108 : reqs3_108.all (threeReqValid C9NineThree.f108)=true := by decide +kernel
theorem tree3_ok_108 : checkThreeTree C9NineThree.f108 (C9NineThree.data C9NineThree.f108)
    reqs3_108 tree3_108 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f108)))
    (start (C9NineThree.data C9NineThree.f108))=true := by decide +kernel
#print axioms reqs3_ok_108
#print axioms tree3_ok_108
def reqs3_109 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_109 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2))) (.collision (7,8))) (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork
  (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2))))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.collision (1,2))) (.collision (7,8))) (.collision (6,7)))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))
  (.collision (1,2)))) (.collision (0,1)))) (.collision (1,2)))) (.collision (7,8))) (.collision (8,17)))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.fork (.demand ((1,10),(6,15))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1))) (.collision (7,8))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.collision (0,1)))))) (.collision (8,17))))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision
  (2,3))) (.collision (2,3))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2)))) (.collision (2,3)))) (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand
  ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2)))) (.collision (2,3))) (.collision (7,8)))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2))) (.collision (7,8))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2)))) (.collision (2,3))) (.collision (8,17))) (.collision (6,7)))) (.fork (.skip (.skip (.fork (.skip (.skip (.fork (.demand ((1,10),(6,15))) (.fork
  (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2))))) (.collision (5,14)))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))) (.collision (20,9))) (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.skip (.fork (.skip (.fork
  (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2)))))) (.collision (2,3))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))))))))) (.skip (.skip (.skip (.skip (.demand ((2,11),(14,17)))))))) (.collision (2,3))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.demand ((2,11),(14,17))))))))))) (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.skip (.fork (.fork (.fork
  (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2)))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2))) (.collision (8,17))) (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1)))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (1,2))) (.collision (0,1)))) (.fork (.skip
  (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.collision (1,2)))) (.collision (6,7)))) (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1)))) (.collision (1,2)))) (.collision (7,8))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))))))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.fork (.demand ((1,10),(6,15))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1)))
  (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (1,2)))))) (.collision (14,17))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand
  ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2)))) (.collision (2,3)))) (.fork (.fork
  (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2)))) (.collision (2,3))) (.collision (7,8)))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2))) (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (1,2)))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))))
  (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2)))) (.collision (2,3)))) (.collision (6,7)))) (.skip (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2)))) (.collision (5,14))))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))) (.collision (20,9))) (.skip (.fork (.skip
  (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2)))))) (.collision (2,3))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))))) (.collision (14,17)))))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))))))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork
  (.skip (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))) (.collision (2,3))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (1,2))))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))))))))))))
theorem reqs3_ok_109 : reqs3_109.all (threeReqValid C9NineThree.f109)=true := by decide +kernel
theorem tree3_ok_109 : checkThreeTree C9NineThree.f109 (C9NineThree.data C9NineThree.f109)
    reqs3_109 tree3_109 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f109)))
    (start (C9NineThree.data C9NineThree.f109))=true := by decide +kernel
#print axioms reqs3_ok_109
#print axioms tree3_ok_109
def reqs3_110 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_110 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_110 : reqs3_110.all (threeReqValid C9NineThree.f110)=true := by decide +kernel
theorem tree3_ok_110 : checkThreeTree C9NineThree.f110 (C9NineThree.data C9NineThree.f110)
    reqs3_110 tree3_110 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f110)))
    (start (C9NineThree.data C9NineThree.f110))=true := by decide +kernel
#print axioms reqs3_ok_110
#print axioms tree3_ok_110
def reqs3_111 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((7,16),(10,13))]
def tree3_111 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_111 : reqs3_111.all (threeReqValid C9NineThree.f111)=true := by decide +kernel
theorem tree3_ok_111 : checkThreeTree C9NineThree.f111 (C9NineThree.data C9NineThree.f111)
    reqs3_111 tree3_111 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f111)))
    (start (C9NineThree.data C9NineThree.f111))=true := by decide +kernel
#print axioms reqs3_ok_111
#print axioms tree3_ok_111
def reqs3_112 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_112 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_112 : reqs3_112.all (threeReqValid C9NineThree.f112)=true := by decide +kernel
theorem tree3_ok_112 : checkThreeTree C9NineThree.f112 (C9NineThree.data C9NineThree.f112)
    reqs3_112 tree3_112 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f112)))
    (start (C9NineThree.data C9NineThree.f112))=true := by decide +kernel
#print axioms reqs3_ok_112
#print axioms tree3_ok_112
def reqs3_113 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_113 : ThreeRejectTree :=
  (.collision (3,12))
theorem reqs3_ok_113 : reqs3_113.all (threeReqValid C9NineThree.f113)=true := by decide +kernel
theorem tree3_ok_113 : checkThreeTree C9NineThree.f113 (C9NineThree.data C9NineThree.f113)
    reqs3_113 tree3_113 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f113)))
    (start (C9NineThree.data C9NineThree.f113))=true := by decide +kernel
#print axioms reqs3_ok_113
#print axioms tree3_ok_113
def reqs3_114 : List ThreeReq := [((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_114 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))))) (.collision (5,6))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (6,15)))) (.collision (4,5))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))
theorem reqs3_ok_114 : reqs3_114.all (threeReqValid C9NineThree.f114)=true := by decide +kernel
theorem tree3_ok_114 : checkThreeTree C9NineThree.f114 (C9NineThree.data C9NineThree.f114)
    reqs3_114 tree3_114 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f114)))
    (start (C9NineThree.data C9NineThree.f114))=true := by decide +kernel
#print axioms reqs3_ok_114
#print axioms tree3_ok_114
def reqs3_115 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_115 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(14,17))) (.collision (7,16)))) (.skip (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (2,3)))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (1,2)))) (.collision (0,1))))) (.collision (5,6))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (2,3))) (.collision (5,6)))))
  (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))
theorem reqs3_ok_115 : reqs3_115.all (threeReqValid C9NineThree.f115)=true := by decide +kernel
theorem tree3_ok_115 : checkThreeTree C9NineThree.f115 (C9NineThree.data C9NineThree.f115)
    reqs3_115 tree3_115 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f115)))
    (start (C9NineThree.data C9NineThree.f115))=true := by decide +kernel
#print axioms reqs3_ok_115
#print axioms tree3_ok_115
def reqs3_116 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_116 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(14,17))) (.collision (5,14))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))))) (.collision (4,5))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))))
theorem reqs3_ok_116 : reqs3_116.all (threeReqValid C9NineThree.f116)=true := by decide +kernel
theorem tree3_ok_116 : checkThreeTree C9NineThree.f116 (C9NineThree.data C9NineThree.f116)
    reqs3_116 tree3_116 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f116)))
    (start (C9NineThree.data C9NineThree.f116))=true := by decide +kernel
#print axioms reqs3_ok_116
#print axioms tree3_ok_116
def reqs3_117 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_117 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(14,17))) (.collision (6,7)))) (.collision (7,16))) (.collision (2,3))) (.collision (1,2))) (.collision (7,16)))) (.collision (6,7)))) (.collision (7,16))) (.collision (2,3))) (.collision (1,2))) (.collision (7,16)))))
theorem reqs3_ok_117 : reqs3_117.all (threeReqValid C9NineThree.f117)=true := by decide +kernel
theorem tree3_ok_117 : checkThreeTree C9NineThree.f117 (C9NineThree.data C9NineThree.f117)
    reqs3_117 tree3_117 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f117)))
    (start (C9NineThree.data C9NineThree.f117))=true := by decide +kernel
#print axioms reqs3_ok_117
#print axioms tree3_ok_117
def reqs3_118 : List ThreeReq := [((1,10),(6,15)),((2,11),(14,17)),((3,12),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_118 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((2,11),(14,17))) (.collision (5,6))) (.collision (6,15))) (.collision (2,3))) (.collision (1,2))) (.collision (6,15))))) (.collision (5,6))) (.collision (6,15))) (.collision (2,3))) (.collision (1,2))) (.collision (6,15)))))
theorem reqs3_ok_118 : reqs3_118.all (threeReqValid C9NineThree.f118)=true := by decide +kernel
theorem tree3_ok_118 : checkThreeTree C9NineThree.f118 (C9NineThree.data C9NineThree.f118)
    reqs3_118 tree3_118 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f118)))
    (start (C9NineThree.data C9NineThree.f118))=true := by decide +kernel
#print axioms reqs3_ok_118
#print axioms tree3_ok_118
def reqs3_119 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_119 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))))
theorem reqs3_ok_119 : reqs3_119.all (threeReqValid C9NineThree.f119)=true := by decide +kernel
theorem tree3_ok_119 : checkThreeTree C9NineThree.f119 (C9NineThree.data C9NineThree.f119)
    reqs3_119 tree3_119 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f119)))
    (start (C9NineThree.data C9NineThree.f119))=true := by decide +kernel
#print axioms reqs3_ok_119
#print axioms tree3_ok_119
def reqs3_120 : List ThreeReq := [((1,10),(6,15)),((2,11),(7,16)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_120 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))) (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))))))) (.skip (.fork (.demand ((2,11),(7,16))) (.skip (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (2,3))))))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.fork (.skip (.fork (.demand
  ((2,11),(7,16))) (.collision (0,1)))) (.skip (.fork (.demand ((2,11),(7,16))) (.collision (0,1))))) (.collision (0,1)))))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))))))) (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2))))) (.collision (0,9))) (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,9))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2)))))))) (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,9))) (.collision (0,9))))
  (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (0,1))))))))) (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (3,4)))) (.collision (1,2)))))) (.collision (3,4)))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2)))) (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (8,0))) (.collision (8,0)))) (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (1,2))))))
  (.collision (7,8)))) (.collision (8,0))) (.collision (0,9))) (.collision (0,9))) (.collision (8,0))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2)))))) (.fork (.demand ((1,10),(6,15))) (.collision (5,6))))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,9))) (.fork (.demand ((1,10),(6,15))) (.collision (5,6))))) (.collision (2,3)))) (.collision (3,12)))) (.skip (.fork (.skip (.fork (.skip
  (.fork (.fork (.demand ((1,10),(6,15))) (.collision (3,12))) (.collision (0,9)))) (.collision (2,3)))) (.collision (7,8))))) (.collision (3,12))) (.collision (2,3))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (3,12)))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))) (.collision (0,9)))) (.collision (3,4))))
  (.collision (2,3))) (.collision (7,8))) (.collision (7,8))))) (.collision (3,4))) (.collision (2,3))) (.collision (0,9))))))) (.collision (3,4))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,9)))) (.collision (0,9))) (.collision (0,1))) (.collision (0,1)))))))))))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.skip (.fork (.fork
  (.skip (.fork (.demand ((2,11),(7,16))) (.skip (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))) (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))))))) (.skip (.fork (.demand ((2,11),(7,16))) (.skip (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))) (.collision (1,2))))))) (.collision (0,1)))) (.collision (0,1)))) (.fork (.demand ((1,10),(6,15))) (.collision (0,1))))) (.collision (1,2)))) (.collision (7,8)))) (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))))))) (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (3,4)))) (.collision (0,1))))))
  (.collision (3,4)))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3)))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (6,7))) (.fork (.demand ((1,10),(6,15))) (.collision (4,5))))) (.collision (1,2))) (.collision (6,7))) (.collision (6,7)))) (.collision (7,8))) (.collision (3,12))) (.collision (2,3))) (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))))) (.collision (5,14))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2))))) (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))) (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))))))) (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (2,3))))))) (.collision (1,2))) (.collision (0,1))))) (.fork (.demand ((1,10),(6,15)))
  (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(14,17))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (2,3))) (.collision (7,8))))) (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,9))) (.collision (0,9)))) (.collision (2,3))))))) (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (3,4)))) (.collision (1,2)))))) (.collision (3,4)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1)))) (.collision (7,8)))) (.collision (6,7))) (.collision (3,12))) (.collision (2,3))) (.collision (2,3)))
  (.collision (2,3))))))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((2,11),(7,16))) (.fork (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (2,3)))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((7,16),(10,13))) (.collision (1,2)))) (.collision (1,2))))))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.skip (.skip (.fork (.demand ((2,11),(7,16))) (.collision (0,1))))) (.collision (0,1)))))) (.collision (5,14)))) (.collision (2,3))) (.collision (0,9))) (.skip (.fork (.skip (.fork
  (.fork (.demand ((1,10),(6,15))) (.collision (0,9))) (.collision (5,6)))) (.collision (2,3)))))) (.skip (.demand ((6,15),(9,12))))) (.fork (.fork (.demand ((6,15),(9,12))) (.collision (3,4))) (.collision (2,3)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,9))) (.collision (0,1)))) (.collision (0,1)))) (.collision (8,17)))) (.collision (5,6))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (1,2))) (.collision (3,4)))) (.collision (1,2))) (.collision
  (0,9))) (.skip (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.collision (0,1))) (.collision (3,4)))) (.collision (1,2)))))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (3,4)))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))))))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(6,15))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))
  (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1)))))) (.fork (.demand ((1,10),(6,15))) (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (8,0)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))))))))))) (.collision (2,3)))
theorem reqs3_ok_120 : reqs3_120.all (threeReqValid C9NineThree.f120)=true := by decide +kernel
theorem tree3_ok_120 : checkThreeTree C9NineThree.f120 (C9NineThree.data C9NineThree.f120)
    reqs3_120 tree3_120 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f120)))
    (start (C9NineThree.data C9NineThree.f120))=true := by decide +kernel
#print axioms reqs3_ok_120
#print axioms tree3_ok_120
def reqs3_121 : List ThreeReq := [((2,11),(7,16)),((2,11),(14,17)),((6,15),(9,12)),((7,16),(10,13))]
def tree3_121 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((6,15),(9,12))) (.collision (3,4))) (.collision (2,3)))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2)))) (.collision (2,3)))) (.collision (6,7))) (.collision (3,4)))) (.collision (1,2))) (.collision (2,3)))) (.collision (1,2)))
theorem reqs3_ok_121 : reqs3_121.all (threeReqValid C9NineThree.f121)=true := by decide +kernel
theorem tree3_ok_121 : checkThreeTree C9NineThree.f121 (C9NineThree.data C9NineThree.f121)
    reqs3_121 tree3_121 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f121)))
    (start (C9NineThree.data C9NineThree.f121))=true := by decide +kernel
#print axioms reqs3_ok_121
#print axioms tree3_ok_121
def threeShard6 : List C9NineThree.Frame := [C9NineThree.f100,C9NineThree.f101,C9NineThree.f102,C9NineThree.f103,C9NineThree.f104,C9NineThree.f105,C9NineThree.f106,C9NineThree.f107,C9NineThree.f108,C9NineThree.f109,C9NineThree.f110,C9NineThree.f111,C9NineThree.f112,C9NineThree.f113,C9NineThree.f114,C9NineThree.f115,C9NineThree.f116,C9NineThree.f117,C9NineThree.f118,C9NineThree.f119,C9NineThree.f120,C9NineThree.f121]
theorem certThreeShard6 (f : C9NineThree.Frame) (h : f∈threeShard6) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_100,tree3_100,reqs3_ok_100,tree3_ok_100⟩
  · subst f; exact ⟨reqs3_101,tree3_101,reqs3_ok_101,tree3_ok_101⟩
  · subst f; exact ⟨reqs3_102,tree3_102,reqs3_ok_102,tree3_ok_102⟩
  · subst f; exact ⟨reqs3_103,tree3_103,reqs3_ok_103,tree3_ok_103⟩
  · subst f; exact ⟨reqs3_104,tree3_104,reqs3_ok_104,tree3_ok_104⟩
  · subst f; exact ⟨reqs3_105,tree3_105,reqs3_ok_105,tree3_ok_105⟩
  · subst f; exact ⟨reqs3_106,tree3_106,reqs3_ok_106,tree3_ok_106⟩
  · subst f; exact ⟨reqs3_107,tree3_107,reqs3_ok_107,tree3_ok_107⟩
  · subst f; exact ⟨reqs3_108,tree3_108,reqs3_ok_108,tree3_ok_108⟩
  · subst f; exact ⟨reqs3_109,tree3_109,reqs3_ok_109,tree3_ok_109⟩
  · subst f; exact ⟨reqs3_110,tree3_110,reqs3_ok_110,tree3_ok_110⟩
  · subst f; exact ⟨reqs3_111,tree3_111,reqs3_ok_111,tree3_ok_111⟩
  · subst f; exact ⟨reqs3_112,tree3_112,reqs3_ok_112,tree3_ok_112⟩
  · subst f; exact ⟨reqs3_113,tree3_113,reqs3_ok_113,tree3_ok_113⟩
  · subst f; exact ⟨reqs3_114,tree3_114,reqs3_ok_114,tree3_ok_114⟩
  · subst f; exact ⟨reqs3_115,tree3_115,reqs3_ok_115,tree3_ok_115⟩
  · subst f; exact ⟨reqs3_116,tree3_116,reqs3_ok_116,tree3_ok_116⟩
  · subst f; exact ⟨reqs3_117,tree3_117,reqs3_ok_117,tree3_ok_117⟩
  · subst f; exact ⟨reqs3_118,tree3_118,reqs3_ok_118,tree3_ok_118⟩
  · subst f; exact ⟨reqs3_119,tree3_119,reqs3_ok_119,tree3_ok_119⟩
  · subst f; exact ⟨reqs3_120,tree3_120,reqs3_ok_120,tree3_ok_120⟩
  · subst f; exact ⟨reqs3_121,tree3_121,reqs3_ok_121,tree3_ok_121⟩
#print axioms certThreeShard6
end C9Collision
