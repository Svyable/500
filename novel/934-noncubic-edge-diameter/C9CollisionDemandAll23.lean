/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9CollisionDemandFrames1
public import C9CollisionDemandFrames2
public import C9CollisionDemandFrames3
public import C9CollisionDemandFrames4
public import C9CollisionDemandFrames5
@[expose] public section
namespace C9Collision
open C9Loss4
def residualNine23 : List C9NineFour.Frame := [C9NineFour.f1,C9NineFour.f2,C9NineFour.f6,C9NineFour.f11,C9NineFour.f13,C9NineFour.f14,C9NineFour.f15,C9NineFour.f21,C9NineFour.f23,C9NineFour.f30,C9NineFour.f33,C9NineFour.f36,C9NineFour.f38,C9NineFour.f41,C9NineFour.f42,C9NineFour.f43,C9NineFour.f46,C9NineFour.f53,C9NineFour.f56,C9NineFour.f59,C9NineFour.f62,C9NineFour.f69,C9NineFour.f71]

theorem certificates23 (f : C9NineFour.Frame) (hf : f∈residualNine23) :
    ∃ reqs : List Req, ∃ c : RejectTree, reqs.all (reqValid f)=true ∧
      checkTree f (C9NineFour.data f) reqs c
        (unorderedPairs (List.range (C9NineFour.P f))) (start (C9NineFour.data f))=true := by
  simp only [residualNine23,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs1,tree1,reqs1_valid,tree1_checked⟩
  · subst f; exact ⟨reqs2,tree2,reqs2_valid,tree2_checked⟩
  · subst f; exact ⟨reqs6,tree6,reqs6_valid,tree6_checked⟩
  · subst f; exact ⟨reqs11,tree11,reqs11_valid,tree11_checked⟩
  · subst f; exact ⟨reqs13,tree13,reqs13_valid,tree13_checked⟩
  · subst f; exact ⟨reqs14,tree14,reqs14_valid,tree14_checked⟩
  · subst f; exact ⟨reqs15,tree15,reqs15_valid,tree15_checked⟩
  · subst f; exact ⟨reqs21,tree21,reqs21_valid,tree21_checked⟩
  · subst f; exact ⟨reqs23,tree23,reqs23_valid,tree23_checked⟩
  · subst f; exact ⟨reqs30,tree30,reqs30_valid,tree30_checked⟩
  · subst f; exact ⟨reqs33,tree33,reqs33_valid,tree33_checked⟩
  · subst f; exact ⟨reqs36,tree36,reqs36_valid,tree36_checked⟩
  · subst f; exact ⟨reqs38,tree38,reqs38_valid,tree38_checked⟩
  · subst f; exact ⟨reqs41,tree41,reqs41_valid,tree41_checked⟩
  · subst f; exact ⟨reqs42,tree42,reqs42_valid,tree42_checked⟩
  · subst f; exact ⟨reqs43,tree43,reqs43_valid,tree43_checked⟩
  · subst f; exact ⟨reqs46,tree46,reqs46_valid,tree46_checked⟩
  · subst f; exact ⟨reqs53,tree53,reqs53_valid,tree53_checked⟩
  · subst f; exact ⟨reqs56,tree56,reqs56_valid,tree56_checked⟩
  · subst f; exact ⟨reqs59,tree59,reqs59_valid,tree59_checked⟩
  · subst f; exact ⟨reqs62,tree62,reqs62_valid,tree62_checked⟩
  · subst f; exact ⟨reqs69,tree69,reqs69_valid,tree69_checked⟩
  · subst f; exact ⟨reqs71,tree71,reqs71_valid,tree71_checked⟩

/-- An absent demand cannot reject a prefix. -/
theorem absent_demand_control :
    checkTree C9NineFour.f1 (C9NineFour.data C9NineFour.f1) []
      (.demand ((0,9),(1,10))) [] (start (C9NineFour.data C9NineFour.f1))=false := by decide +kernel

/-- A local failure certificate is not allowed while an insertion remains. -/
theorem premature_local_control :
    checkTree C9NineFour.f1 (C9NineFour.data C9NineFour.f1) []
      (.localFail 0) [(0,1)] (start (C9NineFour.data C9NineFour.f1))=false := by decide +kernel

/-- A genuine legal insertion cannot be erased by a skip-only certificate. -/
theorem illegal_skip_control :
    checkTree C9NineFour.f1 (C9NineFour.data C9NineFour.f1) []
      (.skip (.localFail 0)) [(0,1)] (start (C9NineFour.data C9NineFour.f1))=false := by decide +kernel

#print axioms certificates23
#print axioms absent_demand_control
#print axioms premature_local_control
#print axioms illegal_skip_control
end C9Collision
