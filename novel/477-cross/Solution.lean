import Double
import Stair
import PivotProof
import Minimum
import Lift
namespace Cross
open Clock List
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem universal : Lift := lift
section
private theorem step0_0 : Trace 0 0 [] := Trace.start
private theorem step0_1 : Trace 0 1 [(0, 1)] :=
  Trace.step (u := (0, 1)) (v := (0, 1)) (rest := []) step0_0
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_2 : Trace 0 2 [(0, 1), (0, 2)] :=
  Trace.step (u := (0, 2)) (v := (0, 2)) (rest := [(0, 1)]) step0_1
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_3 : Trace 1 2 [(0, 1), (1, 1), (1, 2)] :=
  Trace.step (u := (0, 2)) (v := (1, 1)) (rest := [(0, 1), (1, 2)]) step0_2
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_4 : Trace 2 2 [(0, 1), (1, 1), (1, 2), (2, 2)] :=
  Trace.step (u := (2, 2)) (v := (2, 2)) (rest := [(0, 1), (1, 1), (1, 2)]) step0_3
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_5 : Trace 2 3 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2)] :=
  Trace.step (u := (1, 2)) (v := (0, 3)) (rest := [(0, 1), (1, 1), (2, 2), (2, 3)]) step0_4
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_6 : Trace 2 4 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (2, 4)] :=
  Trace.step (u := (2, 4)) (v := (2, 4)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3)]) step0_5
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_7 : Trace 3 4 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (2, 4), (3, 4)] :=
  Trace.step (u := (3, 4)) (v := (3, 4)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (2, 4)]) step0_6
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_8 : Trace 3 5 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4)] :=
  Trace.step (u := (2, 4)) (v := (1, 5)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (3, 4), (3, 5)]) step0_7
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_9 : Trace 3 6 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (3, 6)] :=
  Trace.step (u := (3, 6)) (v := (3, 6)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (1, 5), (3, 4), (3, 5)]) step0_8
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_10 : Trace 4 6 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (3, 6), (4, 6)] :=
  Trace.step (u := (4, 6)) (v := (4, 6)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (1, 5), (3, 4), (3, 5), (3, 6)]) step0_9
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_11 : Trace 4 7 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (2, 7), (4, 7), (4, 6)] :=
  Trace.step (u := (3, 6)) (v := (2, 7)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (1, 5), (3, 4), (3, 5), (4, 6), (4, 7)]) step0_10
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_12 : Trace 5 7 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (2, 7), (5, 7), (5, 6), (4, 6)] :=
  Trace.step (u := (4, 7)) (v := (5, 6)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (1, 5), (3, 4), (3, 5), (2, 7), (4, 6), (5, 7)]) step0_11
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step0_13 : Trace 6 7 [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (6, 3), (6, 7), (5, 7), (5, 6), (4, 6)] :=
  Trace.step (u := (2, 7)) (v := (6, 3)) (rest := [(0, 1), (1, 1), (0, 3), (2, 2), (2, 3), (1, 5), (3, 4), (3, 5), (4, 6), (5, 6), (5, 7), (6, 7)]) step0_12
    (by decide) (by decide) (by decide) (by decide) (by decide)
end
def tile0 : List E := [(0, 1), (1, 1), (0, 3), (2, 3), (2, 2), (1, 5), (3, 5), (3, 4), (6, 3), (6, 7), (5, 7), (5, 6), (4, 6)]
private theorem shape0 (q : Nat) : (tile0.map (place q 6)).Perm ((paths q false).flatMap chain) := by
  have h : tile0.Perm [(0, 3), (6, 3), (0, 1), (1, 1), (1, 5), (3, 5), (3, 4), (2, 3), (2, 2), (6, 7), (5, 7), (5, 6), (4, 6)] := by unfold tile0;decide
  apply (h.map (place q 6)).trans
  have basic (i j : Nat) (u : i ≤ 6) : edge i (q+6+j) = (i,q+6+j) ∧ edge (q+6+j) i = (i,q+6+j) := by
    simp [edge,Nat.min_eq_left (show i ≤ q+6+j by omega),Nat.min_eq_right (show i ≤ q+6+j by omega),Nat.max_eq_left (show i ≤ q+6+j by omega),Nat.max_eq_right (show i ≤ q+6+j by omega)]
  simp [place,paths,chain,(basic 6 3 (by decide)).1,
    (basic 0 3 (by decide)).2,
    (basic 6 1 (by decide)).1,
    (basic 5 1 (by decide)).2,
    (basic 5 5 (by decide)).1,
    (basic 3 5 (by decide)).2,
    (basic 3 4 (by decide)).1,
    (basic 4 3 (by decide)).2,
    (basic 4 2 (by decide)).1,
    (basic 0 7 (by decide)).1,
    (basic 1 7 (by decide)).2,
    (basic 1 6 (by decide)).1,
    (basic 2 6 (by decide)).2]
section
private theorem step1_0 : Trace 0 0 [] := Trace.start
private theorem step1_1 : Trace 0 1 [(0, 1)] :=
  Trace.step (u := (0, 1)) (v := (0, 1)) (rest := []) step1_0
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_2 : Trace 0 2 [(0, 1), (0, 2)] :=
  Trace.step (u := (0, 2)) (v := (0, 2)) (rest := [(0, 1)]) step1_1
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_3 : Trace 1 2 [(0, 1), (1, 1), (1, 2)] :=
  Trace.step (u := (0, 2)) (v := (1, 1)) (rest := [(0, 1), (1, 2)]) step1_2
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_4 : Trace 1 3 [(0, 1), (1, 1), (1, 2), (1, 3)] :=
  Trace.step (u := (1, 3)) (v := (1, 3)) (rest := [(0, 1), (1, 1), (1, 2)]) step1_3
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_5 : Trace 2 3 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] :=
  Trace.step (u := (1, 3)) (v := (2, 2)) (rest := [(0, 1), (1, 1), (1, 2), (2, 3)]) step1_4
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_6 : Trace 2 4 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4)] :=
  Trace.step (u := (2, 4)) (v := (2, 4)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3)]) step1_5
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_7 : Trace 2 5 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)] :=
  Trace.step (u := (2, 5)) (v := (2, 5)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4)]) step1_6
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_8 : Trace 3 5 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5), (3, 5)] :=
  Trace.step (u := (3, 5)) (v := (3, 5)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5)]) step1_7
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_9 : Trace 3 6 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (1, 6), (3, 6), (3, 5)] :=
  Trace.step (u := (2, 5)) (v := (1, 6)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 5), (3, 6)]) step1_8
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_10 : Trace 4 6 [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (4, 3), (4, 6), (3, 6), (3, 5)] :=
  Trace.step (u := (1, 6)) (v := (4, 3)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (3, 5), (3, 6), (4, 6)]) step1_9
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_11 : Trace 4 7 [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (3, 5), (3, 6), (4, 6), (4, 3), (4, 7)] :=
  Trace.step (u := (2, 3)) (v := (0, 5)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (2, 4), (4, 3), (3, 5), (3, 6), (4, 6), (4, 7)]) step1_10
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_12 : Trace 5 7 [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (3, 5), (3, 6), (4, 6), (4, 3), (4, 7), (5, 7)] :=
  Trace.step (u := (5, 7)) (v := (5, 7)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (4, 3), (3, 5), (3, 6), (4, 6), (4, 7)]) step1_11
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem step1_13 : Trace 6 7 [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (3, 5), (3, 6), (4, 6), (4, 3), (6, 5), (6, 7), (5, 7)] :=
  Trace.step (u := (4, 7)) (v := (6, 5)) (rest := [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (4, 3), (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)]) step1_12
    (by decide) (by decide) (by decide) (by decide) (by decide)
end
def tile1 : List E := [(0, 1), (1, 1), (1, 2), (2, 2), (0, 5), (2, 4), (3, 5), (3, 6), (4, 6), (4, 3), (6, 5), (6, 7), (5, 7)]
private theorem shape1 (q : Nat) : (tile1.map (place q 6)).Perm ((paths q true).flatMap chain) := by
  have h : tile1.Perm [(0, 5), (6, 5), (0, 1), (1, 1), (1, 2), (2, 2), (2, 4), (3, 5), (3, 6), (4, 6), (4, 3), (6, 7), (5, 7)] := by unfold tile1;decide
  apply (h.map (place q 6)).trans
  have basic (i j : Nat) (u : i ≤ 6) : edge i (q+6+j) = (i,q+6+j) ∧ edge (q+6+j) i = (i,q+6+j) := by
    simp [edge,Nat.min_eq_left (show i ≤ q+6+j by omega),Nat.min_eq_right (show i ≤ q+6+j by omega),Nat.max_eq_left (show i ≤ q+6+j by omega),Nat.max_eq_right (show i ≤ q+6+j by omega)]
  simp [place,paths,chain,(basic 6 5 (by decide)).1,
    (basic 0 5 (by decide)).2,
    (basic 6 1 (by decide)).1,
    (basic 5 1 (by decide)).2,
    (basic 5 2 (by decide)).1,
    (basic 4 2 (by decide)).2,
    (basic 4 4 (by decide)).1,
    (basic 3 5 (by decide)).2,
    (basic 3 6 (by decide)).1,
    (basic 2 6 (by decide)).2,
    (basic 2 3 (by decide)).1,
    (basic 0 7 (by decide)).1,
    (basic 1 7 (by decide)).2]
theorem cross : Join := by
  intro rev
  obtain ⟨xs,tr,h⟩ : ∃ xs, Trace 6 7 xs ∧ ∀ q, (xs.map (place q 6)).Perm ((paths q rev).flatMap chain) := by
    cases rev
    · exact ⟨tile0,step0_13,shape0⟩
    · exact ⟨tile1,step1_13,shape1⟩
  refine ⟨xs,tr,?_⟩
  intro c q es hist
  obtain ⟨d,t⟩ := lift _ _ _ tr c q es hist
  exact ⟨h q,⟨d,t⟩,Pivot.spectrum _ (q+13) _ t⟩
#print axioms universal
#print axioms cross
end Cross
namespace Cross
theorem minimum : Threshold := sharp
#print axioms minimum
end Cross
theorem Cross.staircase : Cross.Stair := Cross.family
#print axioms Cross.staircase
theorem Cross.largeGap : Cross.Double := Cross.doubling
#print axioms Cross.largeGap
