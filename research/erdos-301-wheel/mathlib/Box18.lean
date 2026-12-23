/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MLThresholds18
import WheelCount
open Finset
namespace Erdos301
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def BL : List ℕ := [1,16,25,27,49,400,432,675,784,1225,1323]
def TL : List ℕ := [6,12,15,20,28,30,35,36,40,45,56,60,72,84,90,105,120,126]
def B : Finset ℕ := BL.toFinset
def T : Finset ℕ := TL.toFinset
def C : Finset ℕ := D.toFinset
theorem count1 : (thresholds T 6).card = 1 := by decide +kernel
theorem box1 : initialBox C 6 = indexBox D 6 := by decide +kernel
theorem count2 : (thresholds T 12).card = 2 := by decide +kernel
theorem box2 : initialBox C 12 = indexBox D 11 := by decide +kernel
theorem count3 : (thresholds T 15).card = 3 := by decide +kernel
theorem box3 : initialBox C 15 = indexBox D 13 := by decide +kernel
theorem count4 : (thresholds T 20).card = 4 := by decide +kernel
theorem box4 : initialBox C 20 = indexBox D 15 := by decide +kernel
theorem count5 : (thresholds T 28).card = 5 := by decide +kernel
theorem box5 : initialBox C 28 = indexBox D 18 := by decide +kernel
theorem count6 : (thresholds T 30).card = 6 := by decide +kernel
theorem box6 : initialBox C 30 = indexBox D 19 := by decide +kernel
theorem count7 : (thresholds T 35).card = 7 := by decide +kernel
theorem box7 : initialBox C 35 = indexBox D 20 := by decide +kernel
theorem count8 : (thresholds T 36).card = 8 := by decide +kernel
theorem box8 : initialBox C 36 = indexBox D 21 := by decide +kernel
theorem count9 : (thresholds T 40).card = 9 := by decide +kernel
theorem box9 : initialBox C 40 = indexBox D 22 := by decide +kernel
theorem count10 : (thresholds T 45).card = 10 := by decide +kernel
theorem box10 : initialBox C 45 = indexBox D 24 := by decide +kernel
theorem count11 : (thresholds T 56).card = 11 := by decide +kernel
theorem box11 : initialBox C 56 = indexBox D 25 := by decide +kernel
theorem count12 : (thresholds T 60).card = 12 := by decide +kernel
theorem box12 : initialBox C 60 = indexBox D 26 := by decide +kernel
theorem count13 : (thresholds T 72).card = 13 := by decide +kernel
theorem box13 : initialBox C 72 = indexBox D 29 := by decide +kernel
theorem count14 : (thresholds T 84).card = 14 := by decide +kernel
theorem box14 : initialBox C 84 = indexBox D 30 := by decide +kernel
theorem count15 : (thresholds T 90).card = 15 := by decide +kernel
theorem box15 : initialBox C 90 = indexBox D 31 := by decide +kernel
theorem count16 : (thresholds T 105).card = 16 := by decide +kernel
theorem box16 : initialBox C 105 = indexBox D 32 := by decide +kernel
theorem count17 : (thresholds T 120).card = 17 := by decide +kernel
theorem box17 : initialBox C 120 = indexBox D 33 := by decide +kernel
theorem count18 : (thresholds T 126).card = 18 := by decide +kernel
theorem box18 : initialBox C 126 = indexBox D 34 := by decide +kernel
theorem certificate (S : Finset ℕ) (_ : S⊆C) (hf : NoUnitFractionSum S) (t : ℕ) (ht : t∈T) : (thresholds T t).card ≤ ((initialBox C t) \ S).card := by
  simp [T,TL] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [count1,box1]; exact omit1 S hf
  · rw [count2,box2]; exact omit2 S hf
  · rw [count3,box3]; exact omit3 S hf
  · rw [count4,box4]; exact omit4 S hf
  · rw [count5,box5]; exact omit5 S hf
  · rw [count6,box6]; exact omit6 S hf
  · rw [count7,box7]; exact omit7 S hf
  · rw [count8,box8]; exact omit8 S hf
  · rw [count9,box9]; exact omit9 S hf
  · rw [count10,box10]; exact omit10 S hf
  · rw [count11,box11]; exact omit11 S hf
  · rw [count12,box12]; exact omit12 S hf
  · rw [count13,box13]; exact omit13 S hf
  · rw [count14,box14]; exact omit14 S hf
  · rw [count15,box15]; exact omit15 S hf
  · rw [count16,box16]; exact omit16 S hf
  · rw [count17,box17]; exact omit17 S hf
  · rw [count18,box18]; exact omit18 S hf
theorem Bpositive : ∀ b∈B, 0<b := by
  intro b hb
  have hh : BL.all (fun i => decide (0 < i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh b (List.mem_toFinset.mp hb))
theorem Cpositive : ∀ b∈C, 0<b := by
  intro b hb
  have hh : D.all (fun i => decide (0 < i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh b (List.mem_toFinset.mp hb))
theorem Tpositive : ∀ b∈T, 0<b := by
  intro b hb
  have hh : TL.all (fun i => decide (0 < i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh b (List.mem_toFinset.mp hb))
theorem divides : ∀ b∈B, ∀ c∈C, b*c ∣ (210:ℕ)^7 := by
  intro b hb c hc
  have hh : BL.all (fun x => D.all (fun y => decide (x*y ∣ (210:ℕ)^7))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh b (List.mem_toFinset.mp hb)) c (List.mem_toFinset.mp hc))
theorem inject : ((B.product C : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).InjOn (fun z => z.1*z.2) := by
  apply card_image_iff.mp
  decide +kernel
theorem numeric : (1 - ∑ b∈B, ∑ t∈T, ((residues 210).card : ℚ)/(210*b*t : ℕ)) = (605258009/729303750:ℚ) := by decide +kernel
theorem error_term : (residues 210).card * B.card * T.card = 9504 := by decide +kernel
theorem bound (N : ℕ) (A : Finset ℕ) (hA : A⊆Icc 1 N) (hf : NoUnitFractionSum A) : (A.card:ℚ) ≤ (605258009/729303750:ℚ)*N + 9504 := by
  have h := affine_budget (M:=210) (e:=7) (B:=B) (C:=C) (T:=T) (by decide) hA hf Bpositive Cpositive Tpositive divides inject certificate
  rw [numeric] at h
  have he : ((residues 210).card:ℚ)*B.card*T.card = 9504 := by exact_mod_cast error_term
  rwa [he] at h

/-- An explicit finite-scale bound below 0.83, with no limiting argument. -/
theorem bound_83 (N : ℕ) (A : Finset ℕ) (hN : 108126746 ≤ N)
    (hA : A ⊆ Icc 1 N) (hf : NoUnitFractionSum A) :
    (A.card : ℚ) ≤ (83/100 : ℚ)*N := by
  have hh := bound N A hA hf
  have hq : (108126746 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  linarith


/-- Same maximum-cardinality interface and conclusion shape as the FC
variant, with a smaller explicit coefficient than its currently linked 25/28.
This does not determine the limit or improve the stronger written 179/240. -/
theorem upper_eighty_three_hundredths (f : ℕ → ℕ)
    (hf : ∀ N, IsMaxNoUnitFractionSumCard N (f N)) :
    ∀ᶠ N : ℕ in Filter.atTop, (f N : ℝ) ≤ (83 / 100 : ℝ) * N := by
  apply Filter.eventually_atTop.mpr
  refine ⟨108126746,fun N hN => ?_⟩
  obtain ⟨A,hA,hfree,hcard⟩ := (hf N).1
  have h := bound_83 N A hN hA hfree
  rw [hcard] at h
  have hreal : ((f N : ℚ) : ℝ) ≤ (((83/100:ℚ)*N : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa using hreal

#print axioms upper_eighty_three_hundredths
#print axioms bound_83
#print axioms bound
end Erdos301
