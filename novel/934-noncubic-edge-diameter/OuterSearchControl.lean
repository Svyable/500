/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A real 6-spoke C9 outer frame from the exact external search,
not a toy instance. Two load-bearing girth deletions expose a
certified optimistic far pair. This checks one actual finite branch,
not the entire 288,062-frame enumeration.
-/
import OuterSearchRules
namespace Erdos934Subcubic.OuterSearch
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def symPairs (es : List (Fin 32×Fin 32)) : Finset (Fin 32×Fin 32) :=
  (es++es.map Prod.swap).toFinset

def realKnown48 : Finset (Fin 32×Fin 32) :=
  symPairs [(0,1),(0,8),(0,9),(1,2),(1,10),(2,3),(2,11),(3,4),(3,12),(4,5),(4,13),(5,6),(5,9),(6,7),(6,10),(7,8),(7,14),(8,12),(9,17),(10,16),(11,15),(11,18),(12,19),(13,15),(13,16),(14,15),(14,17)]

def realOuter48 : State (Fin 32) :=
  ⟨realKnown48,realKnown48∪univ.filter
    fun p : Fin 32×Fin 32=>16≤p.1.val ∧ 16≤p.2.val ∧ p.1≠p.2⟩
def afterFirst48 := erasePair realOuter48 16 18
def afterSecond48 := erasePair afterFirst48 17 18

def firstPath48 : (knownGraph realOuter48).Walk 16 18 :=
  Walk.cons (by decide +kernel) (Walk.cons (show (knownGraph realOuter48).Adj 13 15 from by decide +kernel)
    (Walk.cons (show (knownGraph realOuter48).Adj 15 11 from by decide +kernel)
    (Walk.cons (show (knownGraph realOuter48).Adj 11 18 from by decide +kernel) Walk.nil)))
def secondPath48 : (knownGraph afterFirst48).Walk 17 18 :=
  Walk.cons (by decide +kernel) (Walk.cons (show (knownGraph afterFirst48).Adj 14 15 from by decide +kernel)
    (Walk.cons (show (knownGraph afterFirst48).Adj 15 11 from by decide +kernel)
    (Walk.cons (show (knownGraph afterFirst48).Adj 11 18 from by decide +kernel) Walk.nil)))

/-- Both deletions are needed to expose this specific far pair.
The first three optimistic models still reach vertex 18. -/
theorem realOuter48_controls :
    (18:Fin 32)∈reach realOuter48.possible {5,6} 3 ∧
    (18:Fin 32)∈reach afterFirst48.possible {5,6} 3 ∧
    (18:Fin 32)∈reach (erasePair realOuter48 17 18).possible {5,6} 3 ∧
    (11:Fin 32)∉reach afterSecond48.possible {5,6} 3 ∧
    (18:Fin 32)∉reach afterSecond48.possible {5,6} 3 := by decide +kernel

/-- Actual impossible C9 child-label frame: every cubic,
girth-six no-far completion of these known/configuration edges
is contradictory. -/
theorem realOuter48_impossible : NoCompletion realOuter48 := by
  apply girth_delete (S:=realOuter48) firstPath48
    (by simp [firstPath48,Walk.isPath_def]) (by decide +kernel) (by decide +kernel)
  apply girth_delete (S:=afterFirst48) secondPath48
    (by simp [secondPath48,Walk.isPath_def]) (by decide +kernel) (by decide +kernel)
  exact far_prune (S:=afterSecond48) (u:=5) (v:=6) (x:=11) (y:=18)
    (by decide +kernel) (by decide +kernel) realOuter48_controls.2.2.2.1 realOuter48_controls.2.2.2.2

#print axioms realOuter48_controls
#print axioms realOuter48_impossible
end Erdos934Subcubic.OuterSearch
