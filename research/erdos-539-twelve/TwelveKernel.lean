/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic

open Finset
namespace Erdos539Twelve
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def catalog : List (List ℕ × ℕ) := [
  ([6, 6], 5),
  ([6, 6], 6),
  ([6, 6], 7),
  ([5, 7], 6),
  ([5, 7], 7),
  ([7, 5], 6),
  ([7, 5], 7),
  ([4, 8], 7),
  ([8, 4], 7),
  ([4, 4, 4], 4),
  ([4, 4, 4], 5),
  ([4, 4, 4], 7),
  ([2, 4, 6], 5),
  ([2, 5, 5], 5),
  ([2, 5, 5], 6),
  ([2, 6, 4], 5),
  ([2, 6, 4], 6),
  ([3, 3, 6], 5),
  ([3, 4, 5], 5),
  ([3, 5, 4], 5),
  ([3, 5, 4], 6),
  ([3, 6, 3], 5),
  ([3, 6, 3], 6),
  ([4, 2, 6], 5),
  ([4, 3, 5], 5),
  ([4, 5, 3], 5),
  ([4, 5, 3], 6),
  ([4, 6, 2], 5),
  ([4, 6, 2], 6),
  ([5, 1, 6], 5),
  ([5, 1, 6], 6),
  ([5, 2, 5], 5),
  ([5, 2, 5], 6),
  ([5, 3, 4], 5),
  ([5, 4, 3], 5),
  ([5, 5, 2], 5),
  ([5, 5, 2], 6),
  ([6, 1, 5], 5),
  ([6, 1, 5], 6),
  ([6, 2, 4], 5),
  ([6, 3, 3], 5),
  ([6, 4, 2], 5),
  ([2, 7, 3], 6),
  ([3, 7, 2], 6),
  ([3, 3, 3, 3], 3),
  ([3, 3, 3, 3], 5),
  ([3, 3, 3, 3], 6),
  ([2, 3, 4, 3], 4),
  ([2, 3, 4, 3], 5),
  ([2, 3, 4, 3], 6),
  ([2, 4, 3, 3], 4),
  ([2, 4, 3, 3], 6),
  ([2, 4, 4, 2], 4),
  ([2, 4, 4, 2], 5),
  ([3, 3, 4, 2], 4),
  ([3, 3, 4, 2], 6),
  ([3, 4, 3, 2], 4),
  ([3, 4, 3, 2], 5),
  ([3, 4, 3, 2], 6),
  ([2, 2, 4, 4], 5),
  ([2, 4, 2, 4], 5),
  ([4, 2, 2, 4], 5),
  ([4, 2, 4, 2], 5),
  ([4, 4, 2, 2], 5),
  ([5, 1, 1, 5], 5),
  ([2, 3, 3, 4], 6),
  ([3, 2, 3, 4], 6),
  ([3, 2, 4, 3], 6),
  ([3, 3, 2, 4], 6),
  ([3, 4, 2, 3], 6),
  ([4, 2, 3, 3], 6),
  ([4, 3, 2, 3], 6),
  ([4, 3, 3, 2], 6),
  ([2, 2, 2, 3, 3], 4),
  ([2, 2, 2, 3, 3], 5),
  ([2, 2, 3, 2, 3], 4),
  ([2, 2, 3, 2, 3], 5),
  ([2, 2, 3, 3, 2], 4),
  ([2, 2, 3, 3, 2], 5),
  ([2, 3, 2, 2, 3], 4),
  ([2, 3, 2, 2, 3], 5),
  ([2, 3, 2, 3, 2], 4),
  ([2, 3, 2, 3, 2], 5),
  ([2, 3, 3, 2, 2], 4),
  ([2, 3, 3, 2, 2], 5),
  ([3, 2, 2, 2, 3], 4),
  ([3, 2, 2, 2, 3], 5),
  ([3, 2, 2, 3, 2], 4),
  ([3, 2, 2, 3, 2], 5),
  ([3, 2, 3, 2, 2], 4),
  ([3, 2, 3, 2, 2], 5),
  ([3, 3, 2, 2, 2], 4),
  ([3, 3, 2, 2, 2], 5),
  ([2, 1, 3, 3, 3], 5),
  ([2, 2, 2, 2, 4], 5),
  ([2, 2, 2, 4, 2], 5),
  ([2, 2, 4, 2, 2], 5),
  ([2, 3, 1, 3, 3], 5),
  ([2, 3, 3, 1, 3], 5),
  ([2, 4, 2, 2, 2], 5),
  ([3, 1, 2, 3, 3], 5),
  ([3, 1, 3, 2, 3], 5),
  ([3, 1, 3, 3, 2], 5),
  ([3, 2, 1, 3, 3], 5),
  ([3, 2, 3, 1, 3], 5),
  ([3, 3, 1, 2, 3], 5),
  ([3, 3, 1, 3, 2], 5),
  ([3, 3, 2, 1, 3], 5),
  ([3, 3, 3, 1, 2], 5),
  ([4, 2, 2, 2, 2], 5),
  ([2, 2, 2, 2, 2, 2], 3),
  ([2, 2, 2, 2, 2, 2], 4),
  ([2, 1, 2, 2, 2, 3], 4),
  ([2, 1, 2, 2, 3, 2], 4),
  ([2, 1, 2, 3, 2, 2], 4),
  ([2, 1, 3, 2, 2, 2], 4),
  ([2, 2, 1, 2, 2, 3], 4),
  ([2, 2, 1, 2, 3, 2], 4),
  ([2, 2, 1, 3, 2, 2], 4),
  ([2, 2, 2, 1, 2, 3], 4),
  ([2, 2, 2, 1, 3, 2], 4),
  ([2, 2, 2, 2, 1, 3], 4),
  ([2, 2, 2, 3, 1, 2], 4),
  ([2, 2, 3, 1, 2, 2], 4),
  ([2, 2, 3, 2, 1, 2], 4),
  ([2, 3, 1, 2, 2, 2], 4),
  ([2, 3, 2, 1, 2, 2], 4),
  ([2, 3, 2, 2, 1, 2], 4),
  ([3, 1, 2, 2, 2, 2], 4),
  ([3, 2, 1, 2, 2, 2], 4),
  ([3, 2, 2, 1, 2, 2], 4),
  ([3, 2, 2, 2, 1, 2], 4),
  ([2, 1, 1, 2, 2, 2, 2], 3),
  ([2, 1, 2, 1, 2, 2, 2], 3),
  ([2, 1, 2, 2, 1, 2, 2], 3),
  ([2, 1, 2, 2, 2, 1, 2], 3),
  ([2, 2, 1, 1, 2, 2, 2], 3),
  ([2, 2, 1, 2, 1, 2, 2], 3),
  ([2, 2, 1, 2, 2, 1, 2], 3),
  ([2, 2, 2, 1, 1, 2, 2], 3),
  ([2, 2, 2, 1, 2, 1, 2], 3),
  ([2, 2, 2, 2, 1, 1, 2], 3)
]

def dkey : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => 0
  | d+1,a,b => 9*dkey d (a/9) (b/9)+(a%9-b%9)

def digits (h : List ℕ) : List ℕ :=
  (List.range h.length).flatMap (fun i=>List.replicate (h.getD i 0) i)

def keySet (d : ℕ) (R : List ℕ) : Finset ℕ :=
  (R.toFinset ×ˢ R.toFinset).image (fun xy=>dkey d xy.1 xy.2)

def plusKeys (d x : ℕ) (done : List ℕ) (K : Finset ℕ) : Finset ℕ :=
  done.foldl (fun acc y=>insert (dkey d x y) (insert (dkey d y x) acc)) (insert 0 K)

def digit (p x : ℕ) := (x / 9^p)%9

def budgetOK (K : Finset ℕ) : List ℕ→ℕ→Bool
  | [],_ => true
  | b::bs,p => decide ((K.filter fun x=>digit p x=0).card≤b) &&
    decide ((K.filter fun x=>digit p x≠0).card≤9-b) &&
    budgetOK K bs (p+1)

def lowerCount (n : ℕ) : ℕ :=
  if n≥11 then 9 else if n≥9 then 8 else if n=8 then 7 else if n=7 then 6 else if n=6 then 5 else n

def fibreOK (K : Finset ℕ) (R : List ℕ) : Bool :=
  R.all (fun x=>decide (K.card+lowerCount (R.count x)≤10))

def firstDup (R : List ℕ) : Option ℕ := R.find? (fun x=>R.count x>1)

def walkAux (d : ℕ) (bs : List ℕ) (target : ℕ) :
    List ℕ→List ℕ→List ℕ→Finset ℕ→List (List ℕ)
  | [],rem,done,K => if rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
      budgetOK K bs 0 then [done.reverse] else []
  | a::as,rem,done,K => rem.eraseDups.flatMap fun v =>
      let x:=9*a+v
      if decide (done.headD 0≤x) then
        let K':=plusKeys d x done K
        if K'.card≤9 ∧ budgetOK K' bs 0=true ∧ fibreOK K' (x::done)=true then walkAux d bs target as (rem.erase v) (x::done) K'
        else []
      else []

def walk (d : ℕ) (bs : List ℕ) (target : ℕ) (rem old done : List ℕ) (K : Finset ℕ) :=
  walkAux d bs target old rem done K

def children (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  match firstDup state.1 with
  | none => []
  | some target => catalog.flatMap fun p=>
    (walk (state.2.length+1) (p.2::state.2) target (digits p.1) state.1 [] ∅).map
      (fun r=>(r,p.2::state.2))

def keyList (d : ℕ) (R : List ℕ) : List ℕ :=
  (R.flatMap fun x=>R.map fun y=>dkey d x y).eraseDups

/-- Positive integer weights of all occupied projected shadow buckets.
The remaining keys must each be paid at least one unit. -/
def allocations : List ℕ→ℕ→List (List (ℕ×ℕ))
  | [],_ => [[]]
  | k::ks,b => (List.range (b-ks.length)).flatMap fun n=>
      (allocations ks (b-(n+1))).map (fun rest=>(k,n+1)::rest)

def cost (A : List (ℕ×ℕ)) (k : ℕ) : ℕ := (A.lookup k).getD 0

def multiplicityOK (d : ℕ) (R : List ℕ) : Bool :=
    let keys := keyList d R
    let pts := R.eraseDups
    (allocations keys 9).any fun A=>
      pts.all (fun a=>decide (lowerCount (R.count a)≤cost A 0)) &&
      pts.all fun a=>pts.all fun b=>
        if a=b then true else
          decide (R.count a+R.count b-1≤cost A (dkey d a b)*cost A (dkey d b a))

def supportedChildren (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  (children state).filter fun p=>multiplicityOK p.2.length p.1

def putKey (x : ℕ) (K : List ℕ) : List ℕ :=
  if K.contains x then K else x::K

def plusList (d x : ℕ) (done K : List ℕ) : List ℕ :=
  done.foldl (fun acc y=>putKey (dkey d x y) (putKey (dkey d y x) acc)) (putKey 0 K)

def budgetList (K : List ℕ) : List ℕ→ℕ→Bool
  | [],_ => true
  | b::bs,p => decide ((K.filter fun x=>digit p x=0).length≤b) &&
    decide ((K.filter fun x=>digit p x≠0).length≤9-b) && budgetList K bs (p+1)

def fibreList (K R : List ℕ) : Bool :=
    R.all (fun x=>decide (K.length+lowerCount (R.count x)≤10))

abbrev State := List ℕ×List ℕ
structure Node where
  depth : ℕ
  state : State
  kids : List State

def block0 : List (List ℕ × ℕ) := [([6, 6], 5),([6, 6], 6),([6, 6], 7),([5, 7], 6),([5, 7], 7),([7, 5], 6),([7, 5], 7),([4, 8], 7)]

def block1 : List (List ℕ × ℕ) := [([8, 4], 7),([4, 4, 4], 4),([4, 4, 4], 5),([4, 4, 4], 7),([2, 4, 6], 5),([2, 5, 5], 5),([2, 5, 5], 6),([2, 6, 4], 5)]

def block2 : List (List ℕ × ℕ) := [([2, 6, 4], 6),([3, 3, 6], 5),([3, 4, 5], 5),([3, 5, 4], 5),([3, 5, 4], 6),([3, 6, 3], 5),([3, 6, 3], 6),([4, 2, 6], 5)]

def block3 : List (List ℕ × ℕ) := [([4, 3, 5], 5),([4, 5, 3], 5),([4, 5, 3], 6),([4, 6, 2], 5),([4, 6, 2], 6),([5, 1, 6], 5),([5, 1, 6], 6),([5, 2, 5], 5)]

def block4 : List (List ℕ × ℕ) := [([5, 2, 5], 6),([5, 3, 4], 5),([5, 4, 3], 5),([5, 5, 2], 5),([5, 5, 2], 6),([6, 1, 5], 5),([6, 1, 5], 6),([6, 2, 4], 5)]

def block5 : List (List ℕ × ℕ) := [([6, 3, 3], 5),([6, 4, 2], 5),([2, 7, 3], 6),([3, 7, 2], 6),([3, 3, 3, 3], 3),([3, 3, 3, 3], 5),([3, 3, 3, 3], 6),([2, 3, 4, 3], 4)]

def block6 : List (List ℕ × ℕ) := [([2, 3, 4, 3], 5),([2, 3, 4, 3], 6),([2, 4, 3, 3], 4),([2, 4, 3, 3], 6),([2, 4, 4, 2], 4),([2, 4, 4, 2], 5),([3, 3, 4, 2], 4),([3, 3, 4, 2], 6)]

def block7 : List (List ℕ × ℕ) := [([3, 4, 3, 2], 4),([3, 4, 3, 2], 5),([3, 4, 3, 2], 6),([2, 2, 4, 4], 5),([2, 4, 2, 4], 5),([4, 2, 2, 4], 5),([4, 2, 4, 2], 5),([4, 4, 2, 2], 5)]

def block8 : List (List ℕ × ℕ) := [([5, 1, 1, 5], 5),([2, 3, 3, 4], 6),([3, 2, 3, 4], 6),([3, 2, 4, 3], 6),([3, 3, 2, 4], 6),([3, 4, 2, 3], 6),([4, 2, 3, 3], 6),([4, 3, 2, 3], 6)]

def block9 : List (List ℕ × ℕ) := [([4, 3, 3, 2], 6),([2, 2, 2, 3, 3], 4),([2, 2, 2, 3, 3], 5),([2, 2, 3, 2, 3], 4),([2, 2, 3, 2, 3], 5),([2, 2, 3, 3, 2], 4),([2, 2, 3, 3, 2], 5),([2, 3, 2, 2, 3], 4)]

def block10 : List (List ℕ × ℕ) := [([2, 3, 2, 2, 3], 5),([2, 3, 2, 3, 2], 4),([2, 3, 2, 3, 2], 5),([2, 3, 3, 2, 2], 4),([2, 3, 3, 2, 2], 5),([3, 2, 2, 2, 3], 4),([3, 2, 2, 2, 3], 5),([3, 2, 2, 3, 2], 4)]

def block11 : List (List ℕ × ℕ) := [([3, 2, 2, 3, 2], 5),([3, 2, 3, 2, 2], 4),([3, 2, 3, 2, 2], 5),([3, 3, 2, 2, 2], 4),([3, 3, 2, 2, 2], 5),([2, 1, 3, 3, 3], 5),([2, 2, 2, 2, 4], 5),([2, 2, 2, 4, 2], 5)]

def block12 : List (List ℕ × ℕ) := [([2, 2, 4, 2, 2], 5),([2, 3, 1, 3, 3], 5),([2, 3, 3, 1, 3], 5),([2, 4, 2, 2, 2], 5),([3, 1, 2, 3, 3], 5),([3, 1, 3, 2, 3], 5),([3, 1, 3, 3, 2], 5),([3, 2, 1, 3, 3], 5)]

def block13 : List (List ℕ × ℕ) := [([3, 2, 3, 1, 3], 5),([3, 3, 1, 2, 3], 5),([3, 3, 1, 3, 2], 5),([3, 3, 2, 1, 3], 5),([3, 3, 3, 1, 2], 5),([4, 2, 2, 2, 2], 5),([2, 2, 2, 2, 2, 2], 3),([2, 2, 2, 2, 2, 2], 4)]

def block14 : List (List ℕ × ℕ) := [([2, 1, 2, 2, 2, 3], 4),([2, 1, 2, 2, 3, 2], 4),([2, 1, 2, 3, 2, 2], 4),([2, 1, 3, 2, 2, 2], 4),([2, 2, 1, 2, 2, 3], 4),([2, 2, 1, 2, 3, 2], 4),([2, 2, 1, 3, 2, 2], 4),([2, 2, 2, 1, 2, 3], 4)]

def block15 : List (List ℕ × ℕ) := [([2, 2, 2, 1, 3, 2], 4),([2, 2, 2, 2, 1, 3], 4),([2, 2, 2, 3, 1, 2], 4),([2, 2, 3, 1, 2, 2], 4),([2, 2, 3, 2, 1, 2], 4),([2, 3, 1, 2, 2, 2], 4),([2, 3, 2, 1, 2, 2], 4),([2, 3, 2, 2, 1, 2], 4)]

def block16 : List (List ℕ × ℕ) := [([3, 1, 2, 2, 2, 2], 4),([3, 2, 1, 2, 2, 2], 4),([3, 2, 2, 1, 2, 2], 4),([3, 2, 2, 2, 1, 2], 4),([2, 1, 1, 2, 2, 2, 2], 3),([2, 1, 2, 1, 2, 2, 2], 3),([2, 1, 2, 2, 1, 2, 2], 3),([2, 1, 2, 2, 2, 1, 2], 3)]

def block17 : List (List ℕ × ℕ) := [([2, 2, 1, 1, 2, 2, 2], 3),([2, 2, 1, 2, 1, 2, 2], 3),([2, 2, 1, 2, 2, 1, 2], 3),([2, 2, 2, 1, 1, 2, 2], 3),([2, 2, 2, 1, 2, 1, 2], 3),([2, 2, 2, 2, 1, 1, 2], 3)]

def blocks : List (List (List ℕ × ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17]
theorem catalog_blocks : blocks.flatten=catalog := by decide +kernel

def splitOK (target : ℕ) (old done : List ℕ) : Bool :=
  old.contains target || decide (1<((done.filter fun x=>x/9=target).toFinset.card))

def checkAuxP (d : ℕ) (bs : List ℕ) (target : ℕ) (kids : List State) :
    List ℕ→List ℕ→List ℕ→List ℕ→Bool
  | [],rem,done,K =>
      if rem.isEmpty && decide (1<((done.filter fun x=>x/9=target).toFinset.card)) &&
         budgetList K bs 0
      then !multiplicityOK d done.reverse || decide ((done.reverse,bs)∈kids)
      else true
  | a::as,rem,done,K => rem.eraseDups.all fun v =>
      let x:=9*a+v
      if decide (done.headD 0≤x) then
        let K':=plusList d x done K
        if K'.length≤9 ∧ budgetList K' bs 0=true ∧ fibreList K' (x::done)=true ∧ (K'.length<8 ∨ multiplicityOK d (x::done)=true) ∧ splitOK target as (x::done)=true then
          checkAuxP d bs target kids as (rem.erase v) (x::done) K'
        else true
      else true

def checkBlockP (a : Node) (ps : List (List ℕ×ℕ)) : Bool :=
  match firstDup a.state.1 with
  | none => false
  | some t => ps.all fun p=>
    checkAuxP (a.state.2.length+1) (p.2::a.state.2) t a.kids
      a.state.1 (digits p.1) [] []

structure RNode where
  limit : ℕ
  node : Node

def rcheck (a : RNode) : Bool :=
  checkBlockP a.node (catalog.take (a.limit+1))

theorem rcheck_blocks (a : RNode) (ps : List (List (List ℕ×ℕ)))
    (he : ps.flatten=catalog.take (a.limit+1))
    (h : ps.all (checkBlockP a.node)=true) :
    rcheck a=true := by
  unfold rcheck
  rw [←he]
  cases ht : firstDup a.node.state.1 with
  | none =>
    cases ps with
    | nil =>
      have hlen : catalog.length=142 := by decide
      have hh := congrArg List.length he
      simp only [List.flatten_nil,List.length_nil,List.length_take,hlen] at hh
      omega
    | cons p ps => simp [checkBlockP,ht] at h
  | some t =>
    simp only [checkBlockP,ht,List.all_flatten]
    have heq : checkBlockP a.node = fun ps=>ps.all fun p=>
      checkAuxP (a.node.state.2.length+1) (p.2::a.node.state.2) t a.node.kids
        a.node.state.1 (digits p.1) [] [] := by
      funext ps
      simp only [checkBlockP,ht]
    rw [heq] at h
    exact h

def rootState (p : List ℕ×ℕ) : State := (digits p.1,[p.2])

def rootCovered (nodes : List RNode) : Bool :=
  (List.range catalog.length).all fun j =>
    nodes.any fun a=>decide (a.limit=j ∧ a.node.depth=1 ∧
      a.node.state=rootState (catalog.getD j ([],0)))

def restrictedLink (nodes : List RNode) (a : RNode) : Bool :=
  a.node.kids.all fun s=>nodes.any fun b=>
    decide (b.limit=a.limit ∧ b.node.depth=a.node.depth+1 ∧ b.node.state=s)

end Erdos539Twelve
