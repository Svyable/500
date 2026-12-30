/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Explicit finite three-direct census. -/
module
public import C9NineThreeCensusCore0
public import C9NineThreeCensusCore1
public import C9NineThreeCensusCore2
public import C9NineThreeCensusCore3
public import C9NineThreeCensusCore4
public import C9NineThreeCensusCore5
public import C9NineThreeCensusCore6
public import C9NineThreeCensusCore7
public import C9NineThreeCensusCore8
public import C9NineThreeCensusCore9
public import C9NineThreeCensusCore10
public import C9NineThreeCensusCore11
public import C9NineThreeCensusCore12
public import C9NineThreeCensusCore13
public import C9NineThreeCensusCore14
public import C9NineThreeCensusCore15
public import C9NineThreeCensusCore16
public import C9NineThreeCensusCore17
public import C9NineThreeCensusCore18
public import C9NineThreeCensusCore19
public import C9NineThreeCensusCore20
public import C9NineThreeCensusCore21
public import C9NineThreeCensusCore22
public import C9NineThreeCensusCore23
public import C9NineThreeCensusCore24
public import C9NineThreeCensusCore25
public import C9NineThreeCensusCore26
public import C9NineThreeCensusCore27
public import C9NineThreeCensusCore28
public import C9NineThreeCensusCore29
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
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
