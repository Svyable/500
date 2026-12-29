/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourUpper
public import C9NineFourRemaining0
public import C9NineFourRemaining1
public import C9NineFourRemaining2
public import C9NineFourRemaining3
public import C9NineFourRemaining4
public import C9NineFourRemaining5
public import C9NineFourRemaining6
@[expose] public section
namespace C9NineFour
theorem reject_of_mem_fast (f : Frame) (hf : f∈frames) : rejectFrame f=true := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact upperReject0
  · subst f; exact fastReject1
  · subst f; exact fastReject2
  · subst f; exact upperReject3
  · subst f; exact fastReject4
  · subst f; exact fastReject5
  · subst f; exact fastReject6
  · subst f; exact upperReject7
  · subst f; exact fastReject8
  · subst f; exact upperReject9
  · subst f; exact upperReject10
  · subst f; exact fastReject11
  · subst f; exact upperReject12
  · subst f; exact fastReject13
  · subst f; exact fastReject14
  · subst f; exact fastReject15
  · subst f; exact upperReject16
  · subst f; exact fastReject17
  · subst f; exact upperReject18
  · subst f; exact upperReject19
  · subst f; exact upperReject20
  · subst f; exact fastReject21
  · subst f; exact upperReject22
  · subst f; exact fastReject23
  · subst f; exact upperReject24
  · subst f; exact upperReject25
  · subst f; exact upperReject26
  · subst f; exact upperReject27
  · subst f; exact upperReject28
  · subst f; exact upperReject29
  · subst f; exact fastReject30
  · subst f; exact upperReject31
  · subst f; exact upperReject32
  · subst f; exact fastReject33
  · subst f; exact upperReject34
  · subst f; exact upperReject35
  · subst f; exact fastReject36
  · subst f; exact upperReject37
  · subst f; exact fastReject38
  · subst f; exact upperReject39
  · subst f; exact upperReject40
  · subst f; exact fastReject41
  · subst f; exact fastReject42
  · subst f; exact fastReject43
  · subst f; exact upperReject44
  · subst f; exact upperReject45
  · subst f; exact fastReject46
  · subst f; exact upperReject47
  · subst f; exact upperReject48
  · subst f; exact upperReject49
  · subst f; exact upperReject50
  · subst f; exact upperReject51
  · subst f; exact upperReject52
  · subst f; exact fastReject53
  · subst f; exact upperReject54
  · subst f; exact upperReject55
  · subst f; exact fastReject56
  · subst f; exact upperReject57
  · subst f; exact upperReject58
  · subst f; exact fastReject59
  · subst f; exact upperReject60
  · subst f; exact upperReject61
  · subst f; exact fastReject62
  · subst f; exact upperReject63
  · subst f; exact upperReject64
  · subst f; exact upperReject65
  · subst f; exact upperReject66
  · subst f; exact upperReject67
  · subst f; exact upperReject68
  · subst f; exact fastReject69
  · subst f; exact upperReject70
  · subst f; exact fastReject71
  · subst f; exact upperReject72
#print axioms reject_of_mem_fast
end C9NineFour
