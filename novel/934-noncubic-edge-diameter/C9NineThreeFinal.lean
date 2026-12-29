/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Budget-free final PP predicate for the actual three-direct census.
A BB graph must be legal, and all simultaneous static cross rows must
fit their exact per-positive residual capacities. -/
module
public import C9NineThreeModel
public import C9StaticCapacity
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bbCount (f : Frame) (pp : List Edge) : Nat :=
  pp.length+3*(Z f-2)-9

def bbLegal (f : Frame) (bb : List Edge) : Bool :=
  (List.range (Z f)).all (fun b=>decide ((neighbours bb b).length≤3)) &&
  (safeEdges (List.replicate 32 0) bb).isSome

def bbChoices (f : Frame) (pp : List Edge) : List (List Edge) :=
  (C9NineFour.subsetsOf (unorderedPairs (List.range (Z f))) (bbCount f pp)).filter (bbLegal f)

def survivesBB (f : Frame) (d : Data) (p : PPData) : Bool :=
  (bbChoices f p.pp).any (fun bb=>C9StaticCapacity.canSelect (domains f d p bb) p.rem)

def finalOK (f : Frame) (d : Data) (p : PPData) : Bool :=
  p.pp.all (ppCover d p.pp) &&
  localCrossOK f d p &&
  decide (9≤p.pp.length+3*(Z f-2)) &&
  survivesBB f d p

theorem bbChoices_complete (f : Frame) (pp bb : List Edge)
    (hs : bb.Sublist (unorderedPairs (List.range (Z f))))
    (hl : bb.length=bbCount f pp) (hg : bbLegal f bb=true) :
    bb∈bbChoices f pp := by
  unfold bbChoices
  apply List.mem_filter.mpr
  exact ⟨by rw [←hl];exact C9NineFour.subsetsOf_complete hs,hg⟩

#print axioms bbChoices_complete
end C9NineThree
