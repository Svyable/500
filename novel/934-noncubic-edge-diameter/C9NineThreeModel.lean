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

def singleSlot (es : List Edge) (ms : List (List Nat)) (u : Nat) : Nat :=
  2-(neighbours es u).length-sharedDegree ms u

def parents (f : Frame) : List (List Nat) :=
  f.shared ++ (List.range 9).flatMap (fun u=>List.replicate (singleSlot f.direct f.shared u) [u])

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


def crossDomain (f : Frame) (d : Data) (p : PPData) (k : Nat) : List (List Nat) :=
  let avail := (List.range (P f)).filter (fun u=>decide (0<p.rem.getD u 0))
  (subsets avail k).filter (fun s =>
    (unorderedPairs s).all (fun e=> !(p.near3.getD e.1 0).testBit (18+e.2)) &&
    crossCover d p s)


def localCrossOK (f : Frame) (d : Data) (p : PPData) : Bool :=
  let rows := (List.range 4).flatMap (crossDomain f d p)
  (List.range (P f)).all (fun u =>
    let r := p.rem.getD u 0
    let eligible := rows.filter (fun s=>s.contains u)
    if r=0 then true else if r=1 then !eligible.isEmpty else
      if r=2 then eligible.any (fun a=>eligible.any (fun b=>
        (removeLabel a u).all (fun v=>!(removeLabel b u).contains v)))
      else false)


def domains (f : Frame) (d : Data) (p : PPData) (bb : List Edge) : List (List (List Nat)) :=
  (List.range (Z f)).map (fun b=>crossDomain f d p (3-(neighbours bb b).length))

def hallNeed (bb : List Edge) (U : List Nat) : Nat :=
  (U.map (fun b=>3-(neighbours bb b).length)).foldl (·+·) 0

def support (ds : List (List (List Nat))) (b u : Nat) : Bool :=
  (ds.getD b []).any (fun s=>s.contains u)

def hallCapacity (f : Frame) (p : PPData) (ds : List (List (List Nat))) (U : List Nat) : Nat :=
  ((List.range (P f)).map fun u=>min (p.rem.getD u 0) (U.filter (fun b=>support ds b u)).length).foldl (·+·) 0

def hasHall (f : Frame) (p : PPData) (bb : List Edge) (ds : List (List (List Nat))) : Bool :=
  ((List.range (Z f)).flatMap fun j=>subsets (List.range (Z f)) (j+1)).any
    (fun U=>decide (hallCapacity f p ds U < hallNeed bb U))

def optimistic (f : Frame) (g : Graph) (bb : List Edge) (ds : List (List (List Nat))) : Graph :=
  let off := 18+P f
  let bs := bb.map (fun e=>(off+e.1,off+e.2))
  let cs := (List.range (Z f)).flatMap fun b=>
    ((List.range (P f)).filter (fun u=>support ds b u)).map (fun u=>(18+u,off+b))
  addEdges g (bs++cs)


#print axioms chooseShared_complete
end C9NineThree
