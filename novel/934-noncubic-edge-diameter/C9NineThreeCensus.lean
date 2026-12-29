/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Finite nine-spoke, three-direct model including triple parent masks.
Frame census and native necessity are distinct obligations. -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Frame where
  direct : List Edge
  shared : List (List Nat)

def sharedDegree (ms : List (List Nat)) (u : Nat) : Nat :=
  (ms.filter (fun s=>s.contains u)).length

def parents (f : Frame) : List (List Nat) :=
  f.shared ++ (List.range 9).flatMap (fun u=>List.replicate
    (2-(neighbours f.direct u).length-sharedDegree f.shared u) [u])

def P (f : Frame) : Nat := (parents f).length
def Z (f : Frame) : Nat := 14-P f
def excess (ms : List (List Nat)) : Nat := (ms.map (fun s=>s.length-1)).sum
def loss (ms : List (List Nat)) : Nat := (ms.map (fun s=>(s.length-1)*s.length)).sum
def budget (f : Frame) : Nat := 33-4*loss f.shared

def cycleSpokes : List Edge :=
  ((List.range 9).map fun i=>(i,(i+1)%9)) ++
  ((List.range 9).map fun i=>(i,9+i))

def directAllowed : List Edge :=
  (unorderedPairs (List.range 9)).filter fun e=>
    decide (3≤e.2-e.1 ∧ e.2-e.1≤6)

def edgeCode (e : Edge) : Nat := 9*min e.1 e.2+max e.1 e.2
def insertCode (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a≤b then a::b::bs else b::insertCode a bs
def directKey (es : List Edge) : Nat :=
  (es.foldl (fun a e=>insertCode (edgeCode e) a) []).foldl (fun a v=>81*a+v) 0
def dihedral (s i : Nat) : Nat :=
  if s<9 then (i+s)%9 else ((9-i)+(s%9))%9

def canonicalDirect (es : List Edge) : Bool :=
  (List.range 18).all (fun s=>decide (directKey es ≤ directKey
    (es.map fun e=>(dihedral s e.1,dihedral s e.2))))

def directGood (es : List Edge) : Bool :=
  (List.range 9).all (fun u=>decide ((neighbours es u).length≤2)) &&
  canonicalDirect es &&
  (safeEdges (addEdges (List.replicate 32 0) cycleSpokes)
    (es.map fun e=>(9+e.1,9+e.2))).isSome



def directCores : List (List Edge) :=
  (C9NineFour.subsetsOf directAllowed 3).filter directGood

def baseEdges (f : Frame) : List Edge :=
  cycleSpokes ++ (f.direct.map fun e=>(9+e.1,9+e.2))

def positiveEdges (f : Frame) : List Edge :=
  (List.range (P f)).flatMap fun u=>((parents f).getD u []).map fun v=>(18+u,9+v)

def core (f : Frame) : Graph :=
  addEdges (List.replicate 32 0) (baseEdges f ++ positiveEdges f)

def data (f : Frame) : Data :=
  let ps := parents f
  let g := core f
  ⟨ps.map List.length,ps.map List.length,ps.map arc2,
    (List.range (P f)).map (C9NineFour.raw4 g),g⟩

def directGraph (es : List Edge) : Graph :=
  addEdges (List.replicate 32 0) (baseEdges ⟨es,[]⟩)

-- Pairs followed by their possible third entries (same lexicographic
-- order as the independent exact census).
def sharedCandidates : List (List Nat) :=
  (List.range 9).flatMap fun a=>
    ((List.range 9).filter fun b=>decide (a<b)).flatMap fun b=>
      [ [a,b] ] ++ (((List.range 9).filter fun c=>decide (b<c)).map fun c=>[a,b,c])

def sharedAllowed (es : List Edge) : List (List Nat) :=
  let g := directGraph es
  sharedCandidates.filter fun s=>
    s.all (fun u=>decide ((neighbours es u).length<2)) &&
    (unorderedPairs s).all (fun e=>!near g (9+e.1) (9+e.2) 3)

def demandOK (g : Graph) : Bool :=
  let rs := (List.range 18).map fun u=>reach g (bit u) 3
  (List.range 9).all fun i=>
    let a := rs.getD i 0 ||| rs.getD ((i+1)%9) 0
    (List.range 9).all (fun j=>a.testBit j || a.testBit (9+j))

def tariff (f : Frame) (d : Data) (i : Nat) : Nat :=
  ((List.range (P f)).map (fun u=>
    (3-d.q.getD u 0)*
      ((if (d.a4.getD u 0).testBit i then 1 else 0)+
        2*(if (d.a2.getD u 0).testBit i then 1 else 0)))).foldl (·+·) 0


def frameGood (f : Frame) : Bool :=
  decide (loss f.shared≤8) &&
  (List.range 9).all (fun u=>decide ((neighbours f.direct u).length+
    sharedDegree f.shared u≤2)) &&
  decide (P f≤14) &&
  (safeEdges (directGraph f.direct) (positiveEdges f)).isSome &&
  demandOK (core f) &&
  ((List.range 9).all (fun i=>decide (15≤tariff f (data f) i)))

-- Bound by the necessary total parent-mask loss, not simply a list length.
def chooseShared (xs : List (List Nat)) (B : Nat) : List (List (List Nat)) :=
  match xs with
  | [] => [[]]
  | x::rs =>
    if (x.length-1)*x.length≤B then
      (chooseShared rs (B-(x.length-1)*x.length)).map (fun ys=>x::ys) ++ chooseShared rs B
    else chooseShared rs B

theorem chooseShared_complete {ms xs : List (List Nat)} (h : ms.Sublist xs)
    (B : Nat) (hb : loss ms≤B) : ms∈chooseShared xs B := by
  induction h generalizing B with
  | slnil => simp [chooseShared]
  | @cons s xs e h ih =>
    by_cases he : (e.length-1)*e.length≤B
    · simp only [chooseShared,he,ite_true,List.mem_append]
      exact Or.inr (ih B hb)
    · simpa [chooseShared,he] using ih B hb
  | @cons_cons s xs e h ih =>
    have he : (e.length-1)*e.length≤B := by simp [loss] at hb; omega
    have ht : loss s≤B-(e.length-1)*e.length := by
      simp [loss] at hb ⊢
      omega
    simp only [chooseShared,he,ite_true,List.mem_append]
    exact Or.inl (List.mem_map_of_mem (ih _ ht))

def generatedShared (es : List Edge) : List Frame :=
  (chooseShared (sharedAllowed es) 8).map (fun s=>⟨es,s⟩)

def sameFrame (f g : Frame) : Bool := (f.direct==g.direct) && (f.shared==g.shared)

def dc0 : List Edge := [(0,3),(0,5),(1,4)]
def dc1 : List Edge := [(0,3),(0,5),(1,6)]
def dc2 : List Edge := [(0,3),(0,5),(1,7)]
def dc3 : List Edge := [(0,3),(0,5),(2,5)]
def dc4 : List Edge := [(0,3),(0,5),(2,6)]
def dc5 : List Edge := [(0,3),(0,5),(2,7)]
def dc6 : List Edge := [(0,3),(0,5),(2,8)]
def dc7 : List Edge := [(0,3),(0,5),(3,6)]
def dc8 : List Edge := [(0,3),(0,5),(3,7)]
def dc9 : List Edge := [(0,3),(0,5),(4,7)]
def dc10 : List Edge := [(0,3),(0,5),(4,8)]
def dc11 : List Edge := [(0,3),(0,6),(1,4)]
def dc12 : List Edge := [(0,3),(0,6),(1,5)]
def dc13 : List Edge := [(0,3),(0,6),(1,7)]
def dc14 : List Edge := [(0,3),(0,6),(2,5)]
def dc15 : List Edge := [(0,3),(0,6),(2,7)]
def dc16 : List Edge := [(0,3),(1,4),(2,5)]
def dc17 : List Edge := [(0,3),(1,4),(2,6)]
def dc18 : List Edge := [(0,3),(1,4),(5,8)]
def dc19 : List Edge := [(0,3),(1,5),(2,6)]
def dc20 : List Edge := [(0,3),(1,5),(2,7)]
def dc21 : List Edge := [(0,3),(1,5),(4,7)]
def dc22 : List Edge := [(0,3),(1,5),(4,8)]
def dc23 : List Edge := [(0,3),(1,6),(2,5)]
def dc24 : List Edge := [(0,3),(1,6),(4,7)]
def dc25 : List Edge := [(0,3),(1,6),(4,8)]
def dc26 : List Edge := [(0,3),(1,7),(2,5)]
def dc27 : List Edge := [(0,4),(1,5),(2,6)]
def dc28 : List Edge := [(0,4),(1,5),(2,7)]
def dc29 : List Edge := [(0,4),(1,6),(3,7)]
def listedCores : List (List Edge) := [dc0,dc1,dc2,dc3,dc4,dc5,dc6,dc7,dc8,dc9,dc10,dc11,dc12,dc13,dc14,dc15,dc16,dc17,dc18,dc19,dc20,dc21,dc22,dc23,dc24,dc25,dc26,dc27,dc28,dc29]
def f0 : Frame := ⟨dc0,[[2,6],[2,7],[4,8]]⟩
def f1 : Frame := ⟨dc1,[[1,4],[2,7],[4,8]]⟩
def f2 : Frame := ⟨dc1,[[1,7],[2,7],[4,8]]⟩
def f3 : Frame := ⟨dc1,[[2,4],[2,7],[4,8]]⟩
def f4 : Frame := ⟨dc1,[[2,5],[2,7],[4,8]]⟩
def f5 : Frame := ⟨dc1,[[2,6],[3,7],[4,8]]⟩
def f6 : Frame := ⟨dc1,[[2,7],[2,8],[4,8]]⟩
def f7 : Frame := ⟨dc1,[[2,7],[3,6],[4,8]]⟩
def f8 : Frame := ⟨dc1,[[2,7],[3,7],[4,8]]⟩
def f9 : Frame := ⟨dc1,[[2,7],[4,7],[4,8]]⟩
def f10 : Frame := ⟨dc1,[[2,7],[4,8]]⟩
def f11 : Frame := ⟨dc1,[[2,7],[4,8],[5,7]]⟩
def f12 : Frame := ⟨dc1,[[2,7],[4,8],[6,8]]⟩
def f13 : Frame := ⟨dc2,[[1,4],[2,6],[4,8]]⟩
def f14 : Frame := ⟨dc2,[[1,6],[2,6],[4,8]]⟩
def f15 : Frame := ⟨dc2,[[2,4],[2,6],[4,8]]⟩
def f16 : Frame := ⟨dc2,[[2,5],[2,6],[4,8]]⟩
def f17 : Frame := ⟨dc2,[[2,6],[3,6],[4,8]]⟩
def f18 : Frame := ⟨dc2,[[2,6],[4,6],[4,8]]⟩
def f19 : Frame := ⟨dc2,[[2,6],[4,7],[4,8]]⟩
def f20 : Frame := ⟨dc2,[[2,6],[4,8]]⟩
def f21 : Frame := ⟨dc4,[[1,5],[2,7],[4,8]]⟩
def f22 : Frame := ⟨dc4,[[1,5],[3,7],[4,8]]⟩
def f23 : Frame := ⟨dc4,[[1,6],[3,7],[4,8]]⟩
def f24 : Frame := ⟨dc5,[[1,4],[1,6],[4,8]]⟩
def f25 : Frame := ⟨dc5,[[1,5],[2,6],[4,8]]⟩
def f26 : Frame := ⟨dc5,[[1,6],[2,5],[4,8]]⟩
def f27 : Frame := ⟨dc5,[[1,6],[2,6],[4,8]]⟩
def f28 : Frame := ⟨dc5,[[1,6],[2,8],[4,8]]⟩
def f29 : Frame := ⟨dc5,[[1,6],[3,6],[4,8]]⟩
def f30 : Frame := ⟨dc5,[[1,6],[3,7],[4,8]]⟩
def f31 : Frame := ⟨dc5,[[1,6],[4,6],[4,8]]⟩
def f32 : Frame := ⟨dc5,[[1,6],[4,7],[4,8]]⟩
def f33 : Frame := ⟨dc5,[[1,6],[4,8]]⟩
def f34 : Frame := ⟨dc5,[[1,6],[4,8],[5,7]]⟩
def f35 : Frame := ⟨dc5,[[1,6],[4,8],[6,8]]⟩
def f36 : Frame := ⟨dc7,[[1,6],[2,7],[4,8]]⟩
def f37 : Frame := ⟨dc8,[[1,6],[2,6],[4,8]]⟩
def f38 : Frame := ⟨dc9,[[1,6],[2,6],[3,8]]⟩
def f39 : Frame := ⟨dc9,[[1,6],[2,6],[4,8]]⟩
def f40 : Frame := ⟨dc10,[[1,4],[1,6],[2,7]]⟩
def f41 : Frame := ⟨dc10,[[1,5],[2,6],[2,7]]⟩
def f42 : Frame := ⟨dc10,[[1,6],[1,7],[2,7]]⟩
def f43 : Frame := ⟨dc10,[[1,6],[2,5],[2,7]]⟩
def f44 : Frame := ⟨dc10,[[1,6],[2,6],[2,7]]⟩
def f45 : Frame := ⟨dc10,[[1,6],[2,6],[3,7]]⟩
def f46 : Frame := ⟨dc10,[[1,6],[2,7]]⟩
def f47 : Frame := ⟨dc10,[[1,6],[2,7],[2,8]]⟩
def f48 : Frame := ⟨dc10,[[1,6],[2,7],[3,6]]⟩
def f49 : Frame := ⟨dc10,[[1,6],[2,7],[3,7]]⟩
def f50 : Frame := ⟨dc10,[[1,6],[2,7],[4,7]]⟩
def f51 : Frame := ⟨dc10,[[1,6],[2,7],[5,7]]⟩
def f52 : Frame := ⟨dc10,[[1,6],[2,7],[6,8]]⟩
def f53 : Frame := ⟨dc12,[[1,4],[2,7],[4,8]]⟩
def f54 : Frame := ⟨dc12,[[1,7],[2,7],[4,8]]⟩
def f55 : Frame := ⟨dc12,[[2,4],[2,7],[4,8]]⟩
def f56 : Frame := ⟨dc12,[[2,6],[2,7],[4,8]]⟩
def f57 : Frame := ⟨dc12,[[2,6],[3,7],[4,8]]⟩
def f58 : Frame := ⟨dc12,[[2,7],[2,8],[4,8]]⟩
def f59 : Frame := ⟨dc12,[[2,7],[3,5],[4,8]]⟩
def f60 : Frame := ⟨dc12,[[2,7],[3,7],[4,8]]⟩
def f61 : Frame := ⟨dc12,[[2,7],[4,6],[4,8]]⟩
def f62 : Frame := ⟨dc12,[[2,7],[4,7],[4,8]]⟩
def f63 : Frame := ⟨dc12,[[2,7],[4,8]]⟩
def f64 : Frame := ⟨dc12,[[2,7],[4,8],[5,7]]⟩
def f65 : Frame := ⟨dc12,[[2,7],[4,8],[5,8]]⟩
def f66 : Frame := ⟨dc14,[[1,5],[3,7],[4,8]]⟩
def f67 : Frame := ⟨dc14,[[1,6],[2,7],[4,8]]⟩
def f68 : Frame := ⟨dc14,[[1,6],[3,7],[4,8]]⟩
def f69 : Frame := ⟨dc15,[[1,4],[1,5],[4,8]]⟩
def f70 : Frame := ⟨dc15,[[1,5],[2,4],[4,8]]⟩
def f71 : Frame := ⟨dc15,[[1,5],[2,5],[4,8]]⟩
def f72 : Frame := ⟨dc15,[[1,5],[2,6],[4,8]]⟩
def f73 : Frame := ⟨dc15,[[1,5],[3,5],[4,8]]⟩
def f74 : Frame := ⟨dc15,[[1,5],[3,7],[4,8]]⟩
def f75 : Frame := ⟨dc15,[[1,5],[4,6],[4,8]]⟩
def f76 : Frame := ⟨dc15,[[1,5],[4,7],[4,8]]⟩
def f77 : Frame := ⟨dc15,[[1,5],[4,8]]⟩
def f78 : Frame := ⟨dc15,[[1,5],[4,8],[5,7]]⟩
def f79 : Frame := ⟨dc15,[[1,5],[4,8],[5,8]]⟩
def f80 : Frame := ⟨dc17,[[0,5],[2,7],[4,8]]⟩
def f81 : Frame := ⟨dc18,[[0,4],[2,6],[2,7]]⟩
def f82 : Frame := ⟨dc18,[[0,5],[1,6],[2,7]]⟩
def f83 : Frame := ⟨dc18,[[0,5],[2,6],[2,7]]⟩
def f84 : Frame := ⟨dc18,[[0,6],[1,6],[2,7]]⟩
def f85 : Frame := ⟨dc18,[[0,6],[2,6],[2,7]]⟩
def f86 : Frame := ⟨dc18,[[0,6],[2,6],[2,7],[4,7]]⟩
def f87 : Frame := ⟨dc18,[[0,6],[2,6],[3,7]]⟩
def f88 : Frame := ⟨dc18,[[0,7],[1,6],[2,7]]⟩
def f89 : Frame := ⟨dc18,[[0,7],[2,6],[2,7]]⟩
def f90 : Frame := ⟨dc18,[[0,7],[2,6],[2,7],[4,6]]⟩
def f91 : Frame := ⟨dc18,[[1,5],[2,6],[2,7]]⟩
def f92 : Frame := ⟨dc18,[[1,5],[2,6],[3,7]]⟩
def f93 : Frame := ⟨dc18,[[1,6],[2,5],[2,7]]⟩
def f94 : Frame := ⟨dc18,[[1,6],[2,6],[2,7]]⟩
def f95 : Frame := ⟨dc18,[[1,6],[2,6],[3,7]]⟩
def f96 : Frame := ⟨dc18,[[1,6],[2,7]]⟩
def f97 : Frame := ⟨dc18,[[1,6],[2,7],[2,8]]⟩
def f98 : Frame := ⟨dc18,[[1,6],[2,7],[3,6]]⟩
def f99 : Frame := ⟨dc18,[[1,6],[2,7],[3,7]]⟩
def f100 : Frame := ⟨dc18,[[1,6],[2,7],[3,8]]⟩
def f101 : Frame := ⟨dc18,[[1,6],[2,7],[4,7]]⟩
def f102 : Frame := ⟨dc18,[[1,6],[2,7],[5,7]]⟩
def f103 : Frame := ⟨dc18,[[1,6],[2,7],[6,8]]⟩
def f104 : Frame := ⟨dc18,[[1,7],[2,6],[2,7]]⟩
def f105 : Frame := ⟨dc18,[[1,7],[2,6],[3,7]]⟩
def f106 : Frame := ⟨dc18,[[1,8],[2,6],[2,7]]⟩
def f107 : Frame := ⟨dc18,[[2,5],[2,6],[3,7]]⟩
def f108 : Frame := ⟨dc18,[[2,5,7],[2,6]]⟩
def f109 : Frame := ⟨dc18,[[2,6],[2,7]]⟩
def f110 : Frame := ⟨dc18,[[2,6],[2,7],[3,5]]⟩
def f111 : Frame := ⟨dc18,[[2,6],[2,7],[3,6]]⟩
def f112 : Frame := ⟨dc18,[[2,6],[2,7],[3,7]]⟩
def f113 : Frame := ⟨dc18,[[2,6],[2,7],[3,8]]⟩
def f114 : Frame := ⟨dc18,[[2,6],[2,7],[4,6]]⟩
def f115 : Frame := ⟨dc18,[[2,6],[2,7],[4,7]]⟩
def f116 : Frame := ⟨dc18,[[2,6],[2,7],[4,8]]⟩
def f117 : Frame := ⟨dc18,[[2,6],[2,7],[5,7]]⟩
def f118 : Frame := ⟨dc18,[[2,6],[2,7],[6,8]]⟩
def f119 : Frame := ⟨dc18,[[2,6],[2,8],[3,7]]⟩
def f120 : Frame := ⟨dc18,[[2,6],[3,7]]⟩
def f121 : Frame := ⟨dc18,[[2,6],[3,7],[4,6]]⟩
def f122 : Frame := ⟨dc18,[[2,6],[3,7],[4,7]]⟩
def f123 : Frame := ⟨dc18,[[2,6],[3,7],[4,8]]⟩
def f124 : Frame := ⟨dc18,[[2,6],[3,7],[5,7]]⟩
def f125 : Frame := ⟨dc18,[[2,6],[3,7],[6,8]]⟩
def f126 : Frame := ⟨dc18,[[2,6,8],[2,7]]⟩
def f127 : Frame := ⟨dc19,[[0,4],[2,7],[4,8]]⟩
def f128 : Frame := ⟨dc19,[[0,5],[3,7],[4,8]]⟩
def f129 : Frame := ⟨dc19,[[0,6],[3,7],[4,8]]⟩
def f130 : Frame := ⟨dc19,[[0,7],[2,7],[4,8]]⟩
def f131 : Frame := ⟨dc19,[[1,4],[3,7],[4,8]]⟩
def f132 : Frame := ⟨dc19,[[1,7],[3,7],[4,8]]⟩
def f133 : Frame := ⟨dc19,[[1,8],[3,7],[4,8]]⟩
def f134 : Frame := ⟨dc19,[[2,7],[3,7],[4,8]]⟩
def f135 : Frame := ⟨dc19,[[2,7],[3,8],[4,8]]⟩
def f136 : Frame := ⟨dc19,[[2,7],[4,6],[4,8]]⟩
def f137 : Frame := ⟨dc19,[[2,7],[4,7],[4,8]]⟩
def f138 : Frame := ⟨dc19,[[2,7],[4,8]]⟩
def f139 : Frame := ⟨dc19,[[2,7],[4,8],[5,7]]⟩
def f140 : Frame := ⟨dc19,[[2,7],[4,8],[5,8]]⟩
def f141 : Frame := ⟨dc19,[[2,7],[4,8],[6,8]]⟩
def f142 : Frame := ⟨dc19,[[2,8],[3,7],[4,8]]⟩
def f143 : Frame := ⟨dc19,[[3,7],[4,6],[4,8]]⟩
def f144 : Frame := ⟨dc19,[[3,7],[4,6,8]]⟩
def f145 : Frame := ⟨dc19,[[3,7],[4,7],[4,8]]⟩
def f146 : Frame := ⟨dc19,[[3,7],[4,8]]⟩
def f147 : Frame := ⟨dc19,[[3,7],[4,8],[5,7]]⟩
def f148 : Frame := ⟨dc19,[[3,7],[4,8],[5,8]]⟩
def f149 : Frame := ⟨dc19,[[3,7],[4,8],[6,8]]⟩
def f150 : Frame := ⟨dc20,[[0,4],[1,6],[4,8]]⟩
def f151 : Frame := ⟨dc20,[[0,4],[2,6],[4,8]]⟩
def f152 : Frame := ⟨dc20,[[0,6],[1,6],[4,8]]⟩
def f153 : Frame := ⟨dc20,[[0,6],[2,6],[4,8]]⟩
def f154 : Frame := ⟨dc20,[[1,6],[3,6],[4,8]]⟩
def f155 : Frame := ⟨dc20,[[1,6],[3,8],[4,8]]⟩
def f156 : Frame := ⟨dc20,[[1,6],[4,6],[4,8]]⟩
def f157 : Frame := ⟨dc20,[[1,6],[4,7],[4,8]]⟩
def f158 : Frame := ⟨dc20,[[1,6],[4,8]]⟩
def f159 : Frame := ⟨dc20,[[1,6],[4,8],[5,8]]⟩
def f160 : Frame := ⟨dc20,[[1,6],[4,8],[6,8]]⟩
def f161 : Frame := ⟨dc20,[[2,6],[3,6],[4,8]]⟩
def f162 : Frame := ⟨dc20,[[2,6],[3,8],[4,8]]⟩
def f163 : Frame := ⟨dc20,[[2,6],[4,6],[4,8]]⟩
def f164 : Frame := ⟨dc20,[[2,6],[4,7],[4,8]]⟩
def f165 : Frame := ⟨dc20,[[2,6],[4,8]]⟩
def f166 : Frame := ⟨dc20,[[2,6],[4,8],[5,8]]⟩
def f167 : Frame := ⟨dc20,[[2,6],[4,8],[6,8]]⟩
def f168 : Frame := ⟨dc21,[[0,2],[2,6],[4,8]]⟩
def f169 : Frame := ⟨dc21,[[0,2,6],[4,8]]⟩
def f170 : Frame := ⟨dc21,[[0,5],[2,6],[3,8]]⟩
def f171 : Frame := ⟨dc21,[[0,5],[2,6],[4,8]]⟩
def f172 : Frame := ⟨dc21,[[0,6],[2,6],[3,8]]⟩
def f173 : Frame := ⟨dc21,[[0,6],[2,6],[4,8]]⟩
def f174 : Frame := ⟨dc21,[[0,7],[2,6],[4,8]]⟩
def f175 : Frame := ⟨dc21,[[1,3],[2,6],[4,8]]⟩
def f176 : Frame := ⟨dc21,[[1,4],[2,6],[3,8]]⟩
def f177 : Frame := ⟨dc21,[[1,6],[2,6],[2,8],[4,8]]⟩
def f178 : Frame := ⟨dc21,[[1,6],[2,6],[3,8]]⟩
def f179 : Frame := ⟨dc21,[[1,6],[2,6],[4,8]]⟩
def f180 : Frame := ⟨dc21,[[1,6],[2,7],[3,8]]⟩
def f181 : Frame := ⟨dc21,[[1,6],[2,7],[4,8]]⟩
def f182 : Frame := ⟨dc21,[[1,7],[2,6],[3,8]]⟩
def f183 : Frame := ⟨dc21,[[1,7],[2,6],[4,8]]⟩
def f184 : Frame := ⟨dc21,[[1,8],[2,6],[4,8]]⟩
def f185 : Frame := ⟨dc21,[[2,5],[2,6],[3,8]]⟩
def f186 : Frame := ⟨dc21,[[2,5],[2,6],[3,8],[6,8]]⟩
def f187 : Frame := ⟨dc21,[[2,5],[2,6],[4,8]]⟩
def f188 : Frame := ⟨dc21,[[2,6],[2,7],[3,8]]⟩
def f189 : Frame := ⟨dc21,[[2,6],[2,7],[4,8]]⟩
def f190 : Frame := ⟨dc21,[[2,6],[2,8],[3,8]]⟩
def f191 : Frame := ⟨dc21,[[2,6],[2,8],[4,8]]⟩
def f192 : Frame := ⟨dc21,[[2,6],[3,6],[4,8]]⟩
def f193 : Frame := ⟨dc21,[[2,6],[3,6,8]]⟩
def f194 : Frame := ⟨dc21,[[2,6],[3,8]]⟩
def f195 : Frame := ⟨dc21,[[2,6],[3,8],[4,6]]⟩
def f196 : Frame := ⟨dc21,[[2,6],[3,8],[4,8]]⟩
def f197 : Frame := ⟨dc21,[[2,6],[3,8],[5,7]]⟩
def f198 : Frame := ⟨dc21,[[2,6],[3,8],[5,8]]⟩
def f199 : Frame := ⟨dc21,[[2,6],[3,8],[6,8]]⟩
def f200 : Frame := ⟨dc21,[[2,6],[4,8]]⟩
def f201 : Frame := ⟨dc21,[[2,6],[4,8],[5,8]]⟩
def f202 : Frame := ⟨dc21,[[2,6],[4,8],[6,8]]⟩
def f203 : Frame := ⟨dc22,[[0,4],[1,6],[2,7]]⟩
def f204 : Frame := ⟨dc22,[[0,4],[2,6],[2,7]]⟩
def f205 : Frame := ⟨dc22,[[0,5],[2,6],[2,7]]⟩
def f206 : Frame := ⟨dc22,[[0,5],[2,6],[3,7]]⟩
def f207 : Frame := ⟨dc22,[[0,6],[1,6],[2,7]]⟩
def f208 : Frame := ⟨dc22,[[0,6],[2,6],[2,7]]⟩
def f209 : Frame := ⟨dc22,[[0,6],[2,6],[3,7]]⟩
def f210 : Frame := ⟨dc22,[[0,7],[1,6],[2,7]]⟩
def f211 : Frame := ⟨dc22,[[0,7],[2,6],[2,7]]⟩
def f212 : Frame := ⟨dc22,[[1,4],[2,6],[2,7]]⟩
def f213 : Frame := ⟨dc22,[[1,4],[2,6],[3,7]]⟩
def f214 : Frame := ⟨dc22,[[1,6],[2,4],[2,7]]⟩
def f215 : Frame := ⟨dc22,[[1,6],[2,6],[2,7]]⟩
def f216 : Frame := ⟨dc22,[[1,6],[2,6],[3,7]]⟩
def f217 : Frame := ⟨dc22,[[1,6],[2,7]]⟩
def f218 : Frame := ⟨dc22,[[1,6],[2,7],[2,8]]⟩
def f219 : Frame := ⟨dc22,[[1,6],[2,7],[3,6]]⟩
def f220 : Frame := ⟨dc22,[[1,6],[2,7],[3,7]]⟩
def f221 : Frame := ⟨dc22,[[1,6],[2,7],[3,8]]⟩
def f222 : Frame := ⟨dc22,[[1,6],[2,7],[4,7]]⟩
def f223 : Frame := ⟨dc22,[[1,6],[2,7],[5,7]]⟩
def f224 : Frame := ⟨dc22,[[1,6],[2,7],[6,8]]⟩
def f225 : Frame := ⟨dc22,[[1,7],[2,6],[2,7]]⟩
def f226 : Frame := ⟨dc22,[[1,7],[2,6],[3,7]]⟩
def f227 : Frame := ⟨dc22,[[1,8],[2,6],[2,7]]⟩
def f228 : Frame := ⟨dc22,[[2,5],[2,6],[3,7]]⟩
def f229 : Frame := ⟨dc22,[[2,6],[2,7]]⟩
def f230 : Frame := ⟨dc22,[[2,6],[2,7],[3,5]]⟩
def f231 : Frame := ⟨dc22,[[2,6],[2,7],[3,6]]⟩
def f232 : Frame := ⟨dc22,[[2,6],[2,7],[3,7]]⟩
def f233 : Frame := ⟨dc22,[[2,6],[2,7],[3,8]]⟩
def f234 : Frame := ⟨dc22,[[2,6],[2,7],[4,6]]⟩
def f235 : Frame := ⟨dc22,[[2,6],[2,7],[4,7]]⟩
def f236 : Frame := ⟨dc22,[[2,6],[2,7],[5,7]]⟩
def f237 : Frame := ⟨dc22,[[2,6],[2,7],[5,8]]⟩
def f238 : Frame := ⟨dc22,[[2,6],[2,7],[6,8]]⟩
def f239 : Frame := ⟨dc22,[[2,6],[2,8],[3,7]]⟩
def f240 : Frame := ⟨dc22,[[2,6],[3,7]]⟩
def f241 : Frame := ⟨dc22,[[2,6],[3,7],[4,6]]⟩
def f242 : Frame := ⟨dc22,[[2,6],[3,7],[4,7]]⟩
def f243 : Frame := ⟨dc22,[[2,6],[3,7],[5,7]]⟩
def f244 : Frame := ⟨dc22,[[2,6],[3,7],[5,8]]⟩
def f245 : Frame := ⟨dc22,[[2,6],[3,7],[6,8]]⟩
def f246 : Frame := ⟨dc22,[[2,6,8],[2,7]]⟩
def f247 : Frame := ⟨dc23,[[0,4],[2,7],[4,8]]⟩
def f248 : Frame := ⟨dc23,[[0,5],[3,7],[4,8]]⟩
def f249 : Frame := ⟨dc23,[[0,6],[3,7],[4,8]]⟩
def f250 : Frame := ⟨dc23,[[0,7],[2,7],[4,8]]⟩
def f251 : Frame := ⟨dc23,[[1,4],[3,7],[4,8]]⟩
def f252 : Frame := ⟨dc23,[[1,7],[3,7],[4,8]]⟩
def f253 : Frame := ⟨dc23,[[1,8],[3,7],[4,8]]⟩
def f254 : Frame := ⟨dc23,[[2,7],[3,7],[4,8]]⟩
def f255 : Frame := ⟨dc23,[[2,7],[3,8],[4,8]]⟩
def f256 : Frame := ⟨dc23,[[2,7],[4,6],[4,8]]⟩
def f257 : Frame := ⟨dc23,[[2,7],[4,7],[4,8]]⟩
def f258 : Frame := ⟨dc23,[[2,7],[4,8]]⟩
def f259 : Frame := ⟨dc23,[[2,7],[4,8],[5,8]]⟩
def f260 : Frame := ⟨dc23,[[2,7],[4,8],[6,8]]⟩
def f261 : Frame := ⟨dc23,[[2,8],[3,7],[4,8]]⟩
def f262 : Frame := ⟨dc23,[[3,7],[4,6],[4,8]]⟩
def f263 : Frame := ⟨dc23,[[3,7],[4,6,8]]⟩
def f264 : Frame := ⟨dc23,[[3,7],[4,7],[4,8]]⟩
def f265 : Frame := ⟨dc23,[[3,7],[4,8]]⟩
def f266 : Frame := ⟨dc23,[[3,7],[4,8],[5,7]]⟩
def f267 : Frame := ⟨dc23,[[3,7],[4,8],[5,8]]⟩
def f268 : Frame := ⟨dc23,[[3,7],[4,8],[6,8]]⟩
def f269 : Frame := ⟨dc24,[[0,5],[2,6],[3,8]]⟩
def f270 : Frame := ⟨dc24,[[0,5],[2,6],[4,8]]⟩
def f271 : Frame := ⟨dc24,[[0,5],[2,7],[3,8]]⟩
def f272 : Frame := ⟨dc24,[[0,5],[2,7],[4,8]]⟩
def f273 : Frame := ⟨dc24,[[1,5],[2,6],[3,8]]⟩
def f274 : Frame := ⟨dc24,[[1,5],[2,6],[4,8]]⟩
def f275 : Frame := ⟨dc24,[[1,5],[2,7],[3,8]]⟩
def f276 : Frame := ⟨dc24,[[1,5],[2,7],[4,8]]⟩
def f277 : Frame := ⟨dc25,[[0,4],[1,5],[2,7]]⟩
def f278 : Frame := ⟨dc25,[[0,5],[1,4],[2,7]]⟩
def f279 : Frame := ⟨dc25,[[0,5],[1,5],[2,7]]⟩
def f280 : Frame := ⟨dc25,[[0,5],[1,7],[2,7]]⟩
def f281 : Frame := ⟨dc25,[[0,5],[2,4],[2,7]]⟩
def f282 : Frame := ⟨dc25,[[0,5],[2,5],[2,7]]⟩
def f283 : Frame := ⟨dc25,[[0,5],[2,5,7]]⟩
def f284 : Frame := ⟨dc25,[[0,5],[2,6],[2,7]]⟩
def f285 : Frame := ⟨dc25,[[0,5],[2,6],[3,7]]⟩
def f286 : Frame := ⟨dc25,[[0,5],[2,7]]⟩
def f287 : Frame := ⟨dc25,[[0,5],[2,7],[2,8]]⟩
def f288 : Frame := ⟨dc25,[[0,5],[2,7],[3,6]]⟩
def f289 : Frame := ⟨dc25,[[0,5],[2,7],[3,7]]⟩
def f290 : Frame := ⟨dc25,[[0,5],[2,7],[4,6]]⟩
def f291 : Frame := ⟨dc25,[[0,5],[2,7],[4,7]]⟩
def f292 : Frame := ⟨dc25,[[0,5],[2,7],[5,7]]⟩
def f293 : Frame := ⟨dc25,[[0,5],[2,7],[5,8]]⟩
def f294 : Frame := ⟨dc25,[[0,5],[2,7],[6,8]]⟩
def f295 : Frame := ⟨dc25,[[0,7],[1,5],[2,7]]⟩
def f296 : Frame := ⟨dc25,[[1,5],[2,4],[2,7]]⟩
def f297 : Frame := ⟨dc25,[[1,5],[2,4,7]]⟩
def f298 : Frame := ⟨dc25,[[1,5],[2,5],[2,7]]⟩
def f299 : Frame := ⟨dc25,[[1,5],[2,6],[3,7]]⟩
def f300 : Frame := ⟨dc25,[[1,5],[2,7]]⟩
def f301 : Frame := ⟨dc25,[[1,5],[2,7],[2,8]]⟩
def f302 : Frame := ⟨dc25,[[1,5],[2,7],[3,5]]⟩
def f303 : Frame := ⟨dc25,[[1,5],[2,7],[3,6]]⟩
def f304 : Frame := ⟨dc25,[[1,5],[2,7],[3,7]]⟩
def f305 : Frame := ⟨dc25,[[1,5],[2,7],[3,8]]⟩
def f306 : Frame := ⟨dc25,[[1,5],[2,7],[4,6]]⟩
def f307 : Frame := ⟨dc25,[[1,5],[2,7],[4,7]]⟩
def f308 : Frame := ⟨dc25,[[1,5],[2,7],[5,7]]⟩
def f309 : Frame := ⟨dc25,[[1,5],[2,7],[5,8]]⟩
def f310 : Frame := ⟨dc25,[[1,5],[2,7],[6,8]]⟩
def f311 : Frame := ⟨dc26,[[0,4],[1,6],[4,8]]⟩
def f312 : Frame := ⟨dc26,[[0,4],[2,6],[4,8]]⟩
def f313 : Frame := ⟨dc26,[[0,4],[2,6],[4,8],[6,8]]⟩
def f314 : Frame := ⟨dc26,[[0,6],[1,6],[4,8]]⟩
def f315 : Frame := ⟨dc26,[[0,6],[2,6],[4,8]]⟩
def f316 : Frame := ⟨dc26,[[1,6],[3,6],[4,8]]⟩
def f317 : Frame := ⟨dc26,[[1,6],[3,8],[4,6],[4,8]]⟩
def f318 : Frame := ⟨dc26,[[1,6],[3,8],[4,8]]⟩
def f319 : Frame := ⟨dc26,[[1,6],[4,6],[4,8]]⟩
def f320 : Frame := ⟨dc26,[[1,6],[4,7],[4,8]]⟩
def f321 : Frame := ⟨dc26,[[1,6],[4,8]]⟩
def f322 : Frame := ⟨dc26,[[1,6],[4,8],[5,8]]⟩
def f323 : Frame := ⟨dc26,[[1,6],[4,8],[6,8]]⟩
def f324 : Frame := ⟨dc26,[[2,6],[3,6],[4,8]]⟩
def f325 : Frame := ⟨dc26,[[2,6],[3,8],[4,8]]⟩
def f326 : Frame := ⟨dc26,[[2,6],[4,6],[4,8]]⟩
def f327 : Frame := ⟨dc26,[[2,6],[4,7],[4,8]]⟩
def f328 : Frame := ⟨dc26,[[2,6],[4,8]]⟩
def f329 : Frame := ⟨dc26,[[2,6],[4,8],[5,8]]⟩
def f330 : Frame := ⟨dc26,[[2,6],[4,8],[6,8]]⟩
def f331 : Frame := ⟨dc27,[[0,2],[3,7],[3,8]]⟩
def f332 : Frame := ⟨dc27,[[0,3],[2,7],[3,8]]⟩
def f333 : Frame := ⟨dc27,[[0,5],[2,7],[3,8]]⟩
def f334 : Frame := ⟨dc27,[[0,5],[3,7],[3,8]]⟩
def f335 : Frame := ⟨dc27,[[0,6],[2,7],[3,8]]⟩
def f336 : Frame := ⟨dc27,[[0,6],[3,7],[3,8]]⟩
def f337 : Frame := ⟨dc27,[[0,6],[3,7],[4,8]]⟩
def f338 : Frame := ⟨dc27,[[0,7],[2,7],[3,8]]⟩
def f339 : Frame := ⟨dc27,[[0,7],[3,7],[3,8]]⟩
def f340 : Frame := ⟨dc27,[[0,7],[3,7],[4,8]]⟩
def f341 : Frame := ⟨dc27,[[1,3],[3,7],[4,8]]⟩
def f342 : Frame := ⟨dc27,[[1,4],[2,7],[3,8]]⟩
def f343 : Frame := ⟨dc27,[[1,4],[3,7],[3,8]]⟩
def f344 : Frame := ⟨dc27,[[1,6],[3,7],[3,8]]⟩
def f345 : Frame := ⟨dc27,[[1,6],[3,7],[4,8]]⟩
def f346 : Frame := ⟨dc27,[[1,7],[2,7],[3,8]]⟩
def f347 : Frame := ⟨dc27,[[1,7],[3,7],[3,8]]⟩
def f348 : Frame := ⟨dc27,[[1,7],[3,7],[3,8],[5,8]]⟩
def f349 : Frame := ⟨dc27,[[1,7],[3,7],[4,8]]⟩
def f350 : Frame := ⟨dc27,[[1,8],[2,7],[3,8]]⟩
def f351 : Frame := ⟨dc27,[[1,8],[3,7],[3,8]]⟩
def f352 : Frame := ⟨dc27,[[1,8],[3,7],[3,8],[5,7]]⟩
def f353 : Frame := ⟨dc27,[[2,5],[3,7],[3,8]]⟩
def f354 : Frame := ⟨dc27,[[2,5],[3,7],[4,8]]⟩
def f355 : Frame := ⟨dc27,[[2,7],[3,5],[3,8]]⟩
def f356 : Frame := ⟨dc27,[[2,7],[3,7],[3,8]]⟩
def f357 : Frame := ⟨dc27,[[2,7],[3,7],[4,8]]⟩
def f358 : Frame := ⟨dc27,[[2,7],[3,8]]⟩
def f359 : Frame := ⟨dc27,[[2,7],[3,8],[4,7]]⟩
def f360 : Frame := ⟨dc27,[[2,7],[3,8],[4,8]]⟩
def f361 : Frame := ⟨dc27,[[2,7],[3,8],[5,8]]⟩
def f362 : Frame := ⟨dc27,[[2,7],[3,8],[6,8]]⟩
def f363 : Frame := ⟨dc27,[[2,8],[3,7],[3,8]]⟩
def f364 : Frame := ⟨dc27,[[2,8],[3,7],[4,8]]⟩
def f365 : Frame := ⟨dc27,[[3,6],[3,7],[4,8]]⟩
def f366 : Frame := ⟨dc27,[[3,7],[3,8]]⟩
def f367 : Frame := ⟨dc27,[[3,7],[3,8],[4,6]]⟩
def f368 : Frame := ⟨dc27,[[3,7],[3,8],[4,7]]⟩
def f369 : Frame := ⟨dc27,[[3,7],[3,8],[4,8]]⟩
def f370 : Frame := ⟨dc27,[[3,7],[3,8],[5,7]]⟩
def f371 : Frame := ⟨dc27,[[3,7],[3,8],[5,8]]⟩
def f372 : Frame := ⟨dc27,[[3,7],[3,8],[6,8]]⟩
def f373 : Frame := ⟨dc27,[[3,7],[4,8]]⟩
def f374 : Frame := ⟨dc27,[[3,7],[4,8],[5,7]]⟩
def f375 : Frame := ⟨dc27,[[3,7],[4,8],[5,8]]⟩
def f376 : Frame := ⟨dc27,[[3,7],[4,8],[6,8]]⟩
def f377 : Frame := ⟨dc28,[[0,3],[1,6],[3,8]]⟩
def f378 : Frame := ⟨dc28,[[0,3],[2,6],[3,8]]⟩
def f379 : Frame := ⟨dc28,[[0,5],[2,6],[3,8]]⟩
def f380 : Frame := ⟨dc28,[[0,6],[1,6],[3,8]]⟩
def f381 : Frame := ⟨dc28,[[0,6],[2,6],[3,8]]⟩
def f382 : Frame := ⟨dc28,[[0,7],[1,6],[3,8]]⟩
def f383 : Frame := ⟨dc28,[[0,7],[2,6],[3,8]]⟩
def f384 : Frame := ⟨dc28,[[1,4],[2,6],[3,8]]⟩
def f385 : Frame := ⟨dc28,[[1,6],[2,4],[3,8]]⟩
def f386 : Frame := ⟨dc28,[[1,6],[2,6],[3,8]]⟩
def f387 : Frame := ⟨dc28,[[1,6],[2,8],[3,8]]⟩
def f388 : Frame := ⟨dc28,[[1,6],[3,5],[3,8]]⟩
def f389 : Frame := ⟨dc28,[[1,6],[3,6],[3,8]]⟩
def f390 : Frame := ⟨dc28,[[1,6],[3,7],[3,8]]⟩
def f391 : Frame := ⟨dc28,[[1,6],[3,7],[4,8]]⟩
def f392 : Frame := ⟨dc28,[[1,6],[3,8]]⟩
def f393 : Frame := ⟨dc28,[[1,6],[3,8],[4,7]]⟩
def f394 : Frame := ⟨dc28,[[1,6],[3,8],[4,8]]⟩
def f395 : Frame := ⟨dc28,[[1,6],[3,8],[5,8]]⟩
def f396 : Frame := ⟨dc28,[[1,6],[3,8],[6,8]]⟩
def f397 : Frame := ⟨dc28,[[1,8],[2,6],[3,8]]⟩
def f398 : Frame := ⟨dc28,[[2,6],[3,5],[3,8]]⟩
def f399 : Frame := ⟨dc28,[[2,6],[3,5,8]]⟩
def f400 : Frame := ⟨dc28,[[2,6],[3,6],[3,8]]⟩
def f401 : Frame := ⟨dc28,[[2,6],[3,7],[4,8]]⟩
def f402 : Frame := ⟨dc28,[[2,6],[3,8]]⟩
def f403 : Frame := ⟨dc28,[[2,6],[3,8],[4,6]]⟩
def f404 : Frame := ⟨dc28,[[2,6],[3,8],[4,7]]⟩
def f405 : Frame := ⟨dc28,[[2,6],[3,8],[4,8]]⟩
def f406 : Frame := ⟨dc28,[[2,6],[3,8],[5,7]]⟩
def f407 : Frame := ⟨dc28,[[2,6],[3,8],[5,8]]⟩
def f408 : Frame := ⟨dc28,[[2,6],[3,8],[6,8]]⟩
def f409 : Frame := ⟨dc29,[[0,5],[2,6],[3,8]]⟩
def f410 : Frame := ⟨dc29,[[0,5],[2,6],[4,8]]⟩
def f411 : Frame := ⟨dc29,[[0,5],[2,7],[3,8]]⟩
def f412 : Frame := ⟨dc29,[[0,5],[2,7],[4,8]]⟩
def f413 : Frame := ⟨dc29,[[1,5],[2,6],[3,8]]⟩
def f414 : Frame := ⟨dc29,[[1,5],[2,6],[4,8]]⟩
def f415 : Frame := ⟨dc29,[[1,5],[2,7],[3,8]]⟩
def f416 : Frame := ⟨dc29,[[1,5],[2,7],[4,8]]⟩
def frames : List Frame := [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34,f35,f36,f37,f38,f39,f40,f41,f42,f43,f44,f45,f46,f47,f48,f49,f50,f51,f52,f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f63,f64,f65,f66,f67,f68,f69,f70,f71,f72,f73,f74,f75,f76,f77,f78,f79,f80,f81,f82,f83,f84,f85,f86,f87,f88,f89,f90,f91,f92,f93,f94,f95,f96,f97,f98,f99,f100,f101,f102,f103,f104,f105,f106,f107,f108,f109,f110,f111,f112,f113,f114,f115,f116,f117,f118,f119,f120,f121,f122,f123,f124,f125,f126,f127,f128,f129,f130,f131,f132,f133,f134,f135,f136,f137,f138,f139,f140,f141,f142,f143,f144,f145,f146,f147,f148,f149,f150,f151,f152,f153,f154,f155,f156,f157,f158,f159,f160,f161,f162,f163,f164,f165,f166,f167,f168,f169,f170,f171,f172,f173,f174,f175,f176,f177,f178,f179,f180,f181,f182,f183,f184,f185,f186,f187,f188,f189,f190,f191,f192,f193,f194,f195,f196,f197,f198,f199,f200,f201,f202,f203,f204,f205,f206,f207,f208,f209,f210,f211,f212,f213,f214,f215,f216,f217,f218,f219,f220,f221,f222,f223,f224,f225,f226,f227,f228,f229,f230,f231,f232,f233,f234,f235,f236,f237,f238,f239,f240,f241,f242,f243,f244,f245,f246,f247,f248,f249,f250,f251,f252,f253,f254,f255,f256,f257,f258,f259,f260,f261,f262,f263,f264,f265,f266,f267,f268,f269,f270,f271,f272,f273,f274,f275,f276,f277,f278,f279,f280,f281,f282,f283,f284,f285,f286,f287,f288,f289,f290,f291,f292,f293,f294,f295,f296,f297,f298,f299,f300,f301,f302,f303,f304,f305,f306,f307,f308,f309,f310,f311,f312,f313,f314,f315,f316,f317,f318,f319,f320,f321,f322,f323,f324,f325,f326,f327,f328,f329,f330,f331,f332,f333,f334,f335,f336,f337,f338,f339,f340,f341,f342,f343,f344,f345,f346,f347,f348,f349,f350,f351,f352,f353,f354,f355,f356,f357,f358,f359,f360,f361,f362,f363,f364,f365,f366,f367,f368,f369,f370,f371,f372,f373,f374,f375,f376,f377,f378,f379,f380,f381,f382,f383,f384,f385,f386,f387,f388,f389,f390,f391,f392,f393,f394,f395,f396,f397,f398,f399,f400,f401,f402,f403,f404,f405,f406,f407,f408,f409,f410,f411,f412,f413,f414,f415,f416]

def coverCore (es : List Edge) : Bool :=
  let candidates := frames.filter (fun f=>f.direct==es)
  ((generatedShared es).filter frameGood).all (fun f=>candidates.any (sameFrame f))

theorem direct_coverage : directCores.all (fun es=>listedCores.contains es)=true := by decide +kernel

theorem cover0 : coverCore dc0=true := by decide +kernel
theorem cover1 : coverCore dc1=true := by decide +kernel
theorem cover2 : coverCore dc2=true := by decide +kernel
theorem cover3 : coverCore dc3=true := by decide +kernel
theorem cover4 : coverCore dc4=true := by decide +kernel
theorem cover5 : coverCore dc5=true := by decide +kernel
theorem cover6 : coverCore dc6=true := by decide +kernel
theorem cover7 : coverCore dc7=true := by decide +kernel
theorem cover8 : coverCore dc8=true := by decide +kernel
theorem cover9 : coverCore dc9=true := by decide +kernel
theorem cover10 : coverCore dc10=true := by decide +kernel
theorem cover11 : coverCore dc11=true := by decide +kernel
theorem cover12 : coverCore dc12=true := by decide +kernel
theorem cover13 : coverCore dc13=true := by decide +kernel
theorem cover14 : coverCore dc14=true := by decide +kernel
theorem cover15 : coverCore dc15=true := by decide +kernel
theorem cover16 : coverCore dc16=true := by decide +kernel
theorem cover17 : coverCore dc17=true := by decide +kernel
theorem cover18 : coverCore dc18=true := by decide +kernel
theorem cover19 : coverCore dc19=true := by decide +kernel
theorem cover20 : coverCore dc20=true := by decide +kernel
theorem cover21 : coverCore dc21=true := by decide +kernel
theorem cover22 : coverCore dc22=true := by decide +kernel
theorem cover23 : coverCore dc23=true := by decide +kernel
theorem cover24 : coverCore dc24=true := by decide +kernel
theorem cover25 : coverCore dc25=true := by decide +kernel
theorem cover26 : coverCore dc26=true := by decide +kernel
theorem cover27 : coverCore dc27=true := by decide +kernel
theorem cover28 : coverCore dc28=true := by decide +kernel
theorem cover29 : coverCore dc29=true := by decide +kernel
theorem cover_of_mem (es : List Edge) (h : es∈listedCores) : coverCore es=true := by
  simp only [listedCores,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst es; exact cover0
  · subst es; exact cover1
  · subst es; exact cover2
  · subst es; exact cover3
  · subst es; exact cover4
  · subst es; exact cover5
  · subst es; exact cover6
  · subst es; exact cover7
  · subst es; exact cover8
  · subst es; exact cover9
  · subst es; exact cover10
  · subst es; exact cover11
  · subst es; exact cover12
  · subst es; exact cover13
  · subst es; exact cover14
  · subst es; exact cover15
  · subst es; exact cover16
  · subst es; exact cover17
  · subst es; exact cover18
  · subst es; exact cover19
  · subst es; exact cover20
  · subst es; exact cover21
  · subst es; exact cover22
  · subst es; exact cover23
  · subst es; exact cover24
  · subst es; exact cover25
  · subst es; exact cover26
  · subst es; exact cover27
  · subst es; exact cover28
  · subst es; exact cover29

theorem direct_mem_of_facts (es : List Edge)
    (hsub : List.Sublist es directAllowed) (hlen : es.length=3)
    (hgood : directGood es=true) : es∈directCores := by
  apply List.mem_filter.mpr
  exact ⟨by simpa [hlen] using C9NineFour.subsetsOf_complete hsub,hgood⟩

theorem direct_listed_of_mem (es : List Edge) (h : es∈directCores) :
    es∈listedCores := by
  have he := List.all_eq_true.mp direct_coverage es h
  simpa using he

theorem generated_mem_of_sublist (f : Frame)
    (hsub : List.Sublist f.shared (sharedAllowed f.direct))
    (hloss : loss f.shared≤8) : f∈generatedShared f.direct := by
  cases f with
  | mk direct shared =>
    apply List.mem_map.mpr
    exact ⟨shared,chooseShared_complete hsub 8 hloss,rfl⟩

theorem sameFrame_eq {f g : Frame} (h : sameFrame f g=true) : f=g := by
  cases f with
  | mk a b =>
    cases g with
    | mk c d =>
      simp [sameFrame] at h
      rcases h with ⟨rfl,rfl⟩
      rfl

theorem explicit_frame_of_facts (f : Frame)
    (hdir : List.Sublist f.direct directAllowed)
    (hlen : f.direct.length=3) (hdgood : directGood f.direct=true)
    (hshared : List.Sublist f.shared (sharedAllowed f.direct))
    (hloss : loss f.shared≤8) (hgood : frameGood f=true) :
    f∈frames := by
  have hd := direct_listed_of_mem _ (direct_mem_of_facts _ hdir hlen hdgood)
  have hc := cover_of_mem _ hd
  have hm : f∈(generatedShared f.direct).filter frameGood :=
    List.mem_filter.mpr ⟨generated_mem_of_sublist f hshared hloss,hgood⟩
  have he := List.all_eq_true.mp hc f hm
  obtain ⟨r,hr,hmatch⟩ := List.any_eq_true.mp he
  rw [sameFrame_eq hmatch]
  exact (List.mem_filter.mp hr).1

#print axioms chooseShared_complete
#print axioms direct_coverage
#print axioms cover0
#print axioms cover1
#print axioms cover2
#print axioms cover3
#print axioms cover4
#print axioms cover5
#print axioms cover6
#print axioms cover7
#print axioms cover8
#print axioms cover9
#print axioms cover10
#print axioms cover11
#print axioms cover12
#print axioms cover13
#print axioms cover14
#print axioms cover15
#print axioms cover16
#print axioms cover17
#print axioms cover18
#print axioms cover19
#print axioms cover20
#print axioms cover21
#print axioms cover22
#print axioms cover23
#print axioms cover24
#print axioms cover25
#print axioms cover26
#print axioms cover27
#print axioms cover28
#print axioms cover29
#print axioms cover_of_mem
#print axioms direct_mem_of_facts
#print axioms direct_listed_of_mem
#print axioms generated_mem_of_sublist
#print axioms sameFrame_eq
#print axioms explicit_frame_of_facts
end C9NineThree
