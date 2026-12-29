/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Explicit finite three-direct census. -/
module
public import C9NineThreeFrames
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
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
