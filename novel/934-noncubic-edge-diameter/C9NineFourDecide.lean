/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9NineFourModel
@[expose] public section
namespace C9NineFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem reject0 : rejectFrame f0=true := by decide +kernel
theorem reject1 : rejectFrame f1=true := by decide +kernel
theorem reject2 : rejectFrame f2=true := by decide +kernel
theorem reject3 : rejectFrame f3=true := by decide +kernel
theorem reject4 : rejectFrame f4=true := by decide +kernel
theorem reject5 : rejectFrame f5=true := by decide +kernel
theorem reject6 : rejectFrame f6=true := by decide +kernel
theorem reject7 : rejectFrame f7=true := by decide +kernel
theorem reject8 : rejectFrame f8=true := by decide +kernel
theorem reject9 : rejectFrame f9=true := by decide +kernel
theorem reject10 : rejectFrame f10=true := by decide +kernel
theorem reject11 : rejectFrame f11=true := by decide +kernel
theorem reject12 : rejectFrame f12=true := by decide +kernel
theorem reject13 : rejectFrame f13=true := by decide +kernel
theorem reject14 : rejectFrame f14=true := by decide +kernel
theorem reject15 : rejectFrame f15=true := by decide +kernel
theorem reject16 : rejectFrame f16=true := by decide +kernel
theorem reject17 : rejectFrame f17=true := by decide +kernel
theorem reject18 : rejectFrame f18=true := by decide +kernel
theorem reject19 : rejectFrame f19=true := by decide +kernel
theorem reject20 : rejectFrame f20=true := by decide +kernel
theorem reject21 : rejectFrame f21=true := by decide +kernel
theorem reject22 : rejectFrame f22=true := by decide +kernel
theorem reject23 : rejectFrame f23=true := by decide +kernel
theorem reject24 : rejectFrame f24=true := by decide +kernel
theorem reject25 : rejectFrame f25=true := by decide +kernel
theorem reject26 : rejectFrame f26=true := by decide +kernel
theorem reject27 : rejectFrame f27=true := by decide +kernel
theorem reject28 : rejectFrame f28=true := by decide +kernel
theorem reject29 : rejectFrame f29=true := by decide +kernel
theorem reject30 : rejectFrame f30=true := by decide +kernel
theorem reject31 : rejectFrame f31=true := by decide +kernel
theorem reject32 : rejectFrame f32=true := by decide +kernel
theorem reject33 : rejectFrame f33=true := by decide +kernel
theorem reject34 : rejectFrame f34=true := by decide +kernel
theorem reject35 : rejectFrame f35=true := by decide +kernel
theorem reject36 : rejectFrame f36=true := by decide +kernel
theorem reject37 : rejectFrame f37=true := by decide +kernel
theorem reject38 : rejectFrame f38=true := by decide +kernel
theorem reject39 : rejectFrame f39=true := by decide +kernel
theorem reject40 : rejectFrame f40=true := by decide +kernel
theorem reject41 : rejectFrame f41=true := by decide +kernel
theorem reject42 : rejectFrame f42=true := by decide +kernel
theorem reject43 : rejectFrame f43=true := by decide +kernel
theorem reject44 : rejectFrame f44=true := by decide +kernel
theorem reject45 : rejectFrame f45=true := by decide +kernel
theorem reject46 : rejectFrame f46=true := by decide +kernel
theorem reject47 : rejectFrame f47=true := by decide +kernel
theorem reject48 : rejectFrame f48=true := by decide +kernel
theorem reject49 : rejectFrame f49=true := by decide +kernel
theorem reject50 : rejectFrame f50=true := by decide +kernel
theorem reject51 : rejectFrame f51=true := by decide +kernel
theorem reject52 : rejectFrame f52=true := by decide +kernel
theorem reject53 : rejectFrame f53=true := by decide +kernel
theorem reject54 : rejectFrame f54=true := by decide +kernel
theorem reject55 : rejectFrame f55=true := by decide +kernel
theorem reject56 : rejectFrame f56=true := by decide +kernel
theorem reject57 : rejectFrame f57=true := by decide +kernel
theorem reject58 : rejectFrame f58=true := by decide +kernel
theorem reject59 : rejectFrame f59=true := by decide +kernel
theorem reject60 : rejectFrame f60=true := by decide +kernel
theorem reject61 : rejectFrame f61=true := by decide +kernel
theorem reject62 : rejectFrame f62=true := by decide +kernel
theorem reject63 : rejectFrame f63=true := by decide +kernel
theorem reject64 : rejectFrame f64=true := by decide +kernel
theorem reject65 : rejectFrame f65=true := by decide +kernel
theorem reject66 : rejectFrame f66=true := by decide +kernel
theorem reject67 : rejectFrame f67=true := by decide +kernel
theorem reject68 : rejectFrame f68=true := by decide +kernel
theorem reject69 : rejectFrame f69=true := by decide +kernel
theorem reject70 : rejectFrame f70=true := by decide +kernel
theorem reject71 : rejectFrame f71=true := by decide +kernel
theorem reject72 : rejectFrame f72=true := by decide +kernel

theorem reject_of_mem (f : Frame) (hf : f∈frames) : rejectFrame f=true := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact reject0
  · subst f; exact reject1
  · subst f; exact reject2
  · subst f; exact reject3
  · subst f; exact reject4
  · subst f; exact reject5
  · subst f; exact reject6
  · subst f; exact reject7
  · subst f; exact reject8
  · subst f; exact reject9
  · subst f; exact reject10
  · subst f; exact reject11
  · subst f; exact reject12
  · subst f; exact reject13
  · subst f; exact reject14
  · subst f; exact reject15
  · subst f; exact reject16
  · subst f; exact reject17
  · subst f; exact reject18
  · subst f; exact reject19
  · subst f; exact reject20
  · subst f; exact reject21
  · subst f; exact reject22
  · subst f; exact reject23
  · subst f; exact reject24
  · subst f; exact reject25
  · subst f; exact reject26
  · subst f; exact reject27
  · subst f; exact reject28
  · subst f; exact reject29
  · subst f; exact reject30
  · subst f; exact reject31
  · subst f; exact reject32
  · subst f; exact reject33
  · subst f; exact reject34
  · subst f; exact reject35
  · subst f; exact reject36
  · subst f; exact reject37
  · subst f; exact reject38
  · subst f; exact reject39
  · subst f; exact reject40
  · subst f; exact reject41
  · subst f; exact reject42
  · subst f; exact reject43
  · subst f; exact reject44
  · subst f; exact reject45
  · subst f; exact reject46
  · subst f; exact reject47
  · subst f; exact reject48
  · subst f; exact reject49
  · subst f; exact reject50
  · subst f; exact reject51
  · subst f; exact reject52
  · subst f; exact reject53
  · subst f; exact reject54
  · subst f; exact reject55
  · subst f; exact reject56
  · subst f; exact reject57
  · subst f; exact reject58
  · subst f; exact reject59
  · subst f; exact reject60
  · subst f; exact reject61
  · subst f; exact reject62
  · subst f; exact reject63
  · subst f; exact reject64
  · subst f; exact reject65
  · subst f; exact reject66
  · subst f; exact reject67
  · subst f; exact reject68
  · subst f; exact reject69
  · subst f; exact reject70
  · subst f; exact reject71
  · subst f; exact reject72

#print axioms reject0
#print axioms reject1
#print axioms reject2
#print axioms reject3
#print axioms reject4
#print axioms reject5
#print axioms reject6
#print axioms reject7
#print axioms reject8
#print axioms reject9
#print axioms reject10
#print axioms reject11
#print axioms reject12
#print axioms reject13
#print axioms reject14
#print axioms reject15
#print axioms reject16
#print axioms reject17
#print axioms reject18
#print axioms reject19
#print axioms reject20
#print axioms reject21
#print axioms reject22
#print axioms reject23
#print axioms reject24
#print axioms reject25
#print axioms reject26
#print axioms reject27
#print axioms reject28
#print axioms reject29
#print axioms reject30
#print axioms reject31
#print axioms reject32
#print axioms reject33
#print axioms reject34
#print axioms reject35
#print axioms reject36
#print axioms reject37
#print axioms reject38
#print axioms reject39
#print axioms reject40
#print axioms reject41
#print axioms reject42
#print axioms reject43
#print axioms reject44
#print axioms reject45
#print axioms reject46
#print axioms reject47
#print axioms reject48
#print axioms reject49
#print axioms reject50
#print axioms reject51
#print axioms reject52
#print axioms reject53
#print axioms reject54
#print axioms reject55
#print axioms reject56
#print axioms reject57
#print axioms reject58
#print axioms reject59
#print axioms reject60
#print axioms reject61
#print axioms reject62
#print axioms reject63
#print axioms reject64
#print axioms reject65
#print axioms reject66
#print axioms reject67
#print axioms reject68
#print axioms reject69
#print axioms reject70
#print axioms reject71
#print axioms reject72
#print axioms reject_of_mem
end C9NineFour
