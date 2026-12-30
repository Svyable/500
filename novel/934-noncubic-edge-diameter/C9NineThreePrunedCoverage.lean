/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced three-direct census, using only the verified necessary-clause
generator and the original unmodified frameGood decision.
-/
module
public import C9NineThreePrunedCensus
public import C9NineThreeFrames
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def prunedSurvivors (es : List Edge) : List Frame :=
  (generatedSharedPruned es).filter frameGood

def prunedCoreMatches (es : List Edge) (expected : List Frame) : Bool :=
  let actual := prunedSurvivors es
  actual.all (fun f=>expected.any (sameFrame f)) &&
  expected.all (fun f=>actual.any (sameFrame f)) &&
  decide (actual.length=expected.length)

theorem sameFrame_eq_pruned {f g : Frame} (h : sameFrame f g=true) : f=g := by
  cases f with
  | mk a b =>
    cases g with
    | mk c d =>
      simp [sameFrame] at h
      rcases h with ⟨rfl,rfl⟩
      rfl

theorem pruned_survivor_of_facts (f : Frame)
    (hs : f.shared.Sublist (sharedAllowed f.direct))
    (hl : loss f.shared≤8)
    (hd : parentDegreeOK f.direct f.shared=true)
    (hc : coversDemands (missingDemands f.direct) f.shared=true)
    (hg : frameGood f=true) :
    f∈prunedSurvivors f.direct := by
  exact List.mem_filter.mpr ⟨generatedPruned_complete f hs hl hd hc,hg⟩

theorem pruned_matches_covers {es : List Edge} {expected : List Frame}
    (hm : prunedCoreMatches es expected=true) {f : Frame}
    (hf : f∈prunedSurvivors es) : f∈expected := by
  unfold prunedCoreMatches at hm
  simp only [Bool.and_eq_true] at hm
  have he := List.all_eq_true.mp hm.1.1 f hf
  obtain ⟨r,hr,heq⟩ := List.any_eq_true.mp he
  rw [sameFrame_eq_pruned heq]
  exact hr

theorem prunedCore0_matches : prunedCoreMatches dc0 [f0]=true := by decide +kernel

theorem prunedCore0_expected (f : Frame)
    (he : f.direct=dc0)
    (hs : f.shared.Sublist (sharedAllowed f.direct))
    (hl : loss f.shared≤8)
    (hd : parentDegreeOK f.direct f.shared=true)
    (hc : coversDemands (missingDemands f.direct) f.shared=true)
    (hg : frameGood f=true) :
    f=f0 := by
  have hf := pruned_survivor_of_facts f hs hl hd hc hg
  rw [he] at hf
  simpa using pruned_matches_covers prunedCore0_matches hf

#print axioms sameFrame_eq_pruned
#print axioms pruned_survivor_of_facts
#print axioms pruned_matches_covers
#print axioms prunedCore0_matches
#print axioms prunedCore0_expected
end C9NineThree
