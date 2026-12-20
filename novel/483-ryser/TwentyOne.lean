import TwentyOneCore

namespace Ryser.Exchange

section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem f0 : rowTest id (guardTwo false) 0 = true := by decide +kernel
private theorem f1 : rowTest id (guardTwo false) 1 = true := by decide +kernel
private theorem f2 : rowTest id (guardTwo false) 2 = true := by decide +kernel
private theorem f3 : rowTest id (guardTwo false) 3 = true := by decide +kernel
private theorem f4 : rowTest id (guardTwo false) 4 = true := by decide +kernel
private theorem f5 : rowTest id (guardTwo false) 5 = true := by decide +kernel
private theorem f6 : rowTest id (guardTwo false) 6 = true := by decide +kernel
private theorem f7 : rowTest id (guardTwo false) 7 = true := by decide +kernel
private theorem f8 : rowTest id (guardTwo false) 8 = true := by decide +kernel
private theorem f9 : rowTest id (guardTwo false) 9 = true := by decide +kernel
private theorem f10 : rowTest id (guardTwo false) 10 = true := by decide +kernel
private theorem f11 : rowTest id (guardTwo false) 11 = true := by decide +kernel
private theorem f12 : rowTest id (guardTwo false) 12 = true := by decide +kernel
private theorem f13 : rowTest id (guardTwo false) 13 = true := by decide +kernel
private theorem f14 : rowTest id (guardTwo false) 14 = true := by decide +kernel
private theorem f15 : rowTest id (guardTwo false) 15 = true := by decide +kernel
private theorem f16 : rowTest id (guardTwo false) 16 = true := by decide +kernel
private theorem f17 : rowTest id (guardTwo false) 17 = true := by decide +kernel
private theorem f18 : rowTest id (guardTwo false) 18 = true := by decide +kernel
private theorem f19 : rowTest id (guardTwo false) 19 = true := by decide +kernel
private theorem f20 : rowTest id (guardTwo false) 20 = true := by decide +kernel
private theorem fAll : ∀ i, rowTest id (guardTwo false) i = true := by
  intro i
  have cases21 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases cases21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f15
  · exact f16
  · exact f17
  · exact f18
  · exact f19
  · exact f20

private theorem g0 : rowTest goal21 (guardTwo true) 0 = true := by decide +kernel
private theorem g1 : rowTest goal21 (guardTwo true) 1 = true := by decide +kernel
private theorem g2 : rowTest goal21 (guardTwo true) 2 = true := by decide +kernel
private theorem g3 : rowTest goal21 (guardTwo true) 3 = true := by decide +kernel
private theorem g4 : rowTest goal21 (guardTwo true) 4 = true := by decide +kernel
private theorem g5 : rowTest goal21 (guardTwo true) 5 = true := by decide +kernel
private theorem g6 : rowTest goal21 (guardTwo true) 6 = true := by decide +kernel
private theorem g7 : rowTest goal21 (guardTwo true) 7 = true := by decide +kernel
private theorem g8 : rowTest goal21 (guardTwo true) 8 = true := by decide +kernel
private theorem g9 : rowTest goal21 (guardTwo true) 9 = true := by decide +kernel
private theorem g10 : rowTest goal21 (guardTwo true) 10 = true := by decide +kernel
private theorem g11 : rowTest goal21 (guardTwo true) 11 = true := by decide +kernel
private theorem g12 : rowTest goal21 (guardTwo true) 12 = true := by decide +kernel
private theorem g13 : rowTest goal21 (guardTwo true) 13 = true := by decide +kernel
private theorem g14 : rowTest goal21 (guardTwo true) 14 = true := by decide +kernel
private theorem g15 : rowTest goal21 (guardTwo true) 15 = true := by decide +kernel
private theorem g16 : rowTest goal21 (guardTwo true) 16 = true := by decide +kernel
private theorem g17 : rowTest goal21 (guardTwo true) 17 = true := by decide +kernel
private theorem g18 : rowTest goal21 (guardTwo true) 18 = true := by decide +kernel
private theorem g19 : rowTest goal21 (guardTwo true) 19 = true := by decide +kernel
private theorem g20 : rowTest goal21 (guardTwo true) 20 = true := by decide +kernel
private theorem gAll : ∀ i, rowTest goal21 (guardTwo true) i = true := by
  intro i
  have cases21 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases cases21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20

end

theorem exact_eight21 :
    Latin long21 ∧ Valid (id : Order 21) ∧ Valid goal21 ∧ Cycle3 id goal21 0 1 2 ∧
    holes long21 id = [20] ∧ holes long21 goal21 = [20] ∧
    Route long21 goal21 id 8 ∧ ¬ Route long21 goal21 id 7 := by
  exact exact_eight21_of_cut fAll gAll

#print axioms exact_eight21

end Ryser.Exchange
