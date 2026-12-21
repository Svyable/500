/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import Init

namespace SmallCutTwins

-- Vertex 0 is the root. For all other vertices the entry is the parent.
def leftParents : Array Nat := #[0,0,1,1,1,1,0,6,7,6,9]
def rightParents : Array Nat := #[0,0,1,1,1,4,0,6,6,6,9]

def component (p : Array Nat) (cut : List Nat) : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v => if v == 0 || cut.contains v then v else component p cut fuel p[v]!

def insertBy (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy le a bs

def sortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insertBy le a (sortBy le as)

def signature (p : Array Nat) (cut : List Nat) : Nat × List Nat :=
  let reps := (List.range p.size).map (component p cut p.size)
  let weight := fun v => (reps.filter (· == v)).length
  (weight 0, sortBy (· ≤ ·) (cut.map weight))

def oneCuts := (List.range 10).map fun i => [i+1]
def twoCuts := (List.range 10).flatMap fun i =>
  ((List.range 10).filter (i < ·)).map fun j => [i+1,j+1]

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: b, c :: d => a < c || (a == c && lexLE b d)

def deck (p : Array Nat) (cuts : List (List Nat)) : List (Nat × List Nat) :=
  sortBy (fun (a,b) (c,d) => a < c || (a == c && lexLE b d)) (cuts.map (signature p))

theorem parents_valid :
    (List.range 10).all (fun i => leftParents[i+1]! < i+1 && rightParents[i+1]! < i+1)
    = true := by decide +kernel

theorem seed_agrees :
    deck leftParents [[]] = deck rightParents [[]] ∧
    deck leftParents oneCuts = deck rightParents oneCuts ∧
    deck leftParents twoCuts = deck rightParents twoCuts := by decide +kernel

-- Each root has two branches of order five. Exactly one left branch
-- starts at a vertex with four children; neither right branch does.
def childCount (p : Array Nat) (v : Nat) : Nat :=
  ((List.range 10).filter (fun i => p[i+1]! == v)).length

theorem seed_distinguishes :
    childCount leftParents 1 = 4 ∧
    ((List.range 10).filter (fun i => rightParents[i+1]! == 0)).all
      (fun i => childCount rightParents (i+1) != 4) = true := by decide +kernel

#print axioms parents_valid
#print axioms seed_agrees
#print axioms seed_distinguishes

end SmallCutTwins
