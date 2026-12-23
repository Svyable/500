/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import Sharpness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanE165Cert
open KleitmanLocalStability (first H O encode bit_encode member_class wt_split h_o)

def starCandidates (h : Nat) (hs os : List Nat) : List Nat :=
  hs.map (fun i => 2^h ||| 2^i) ++
  os.flatMap (fun i => (os.filter (fun j => decide (i < j))).map
    (fun j => 2^h ||| 2^i ||| 2^j))

theorem one_list {l : List Nat} (he : l.length = 1) : ∃ x, l = [x] := by
  cases l with
  | nil => simp at he
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x,rfl⟩
    | cons y ys => simp at he

theorem two_list {l : List Nat} (he : l.length = 2) : ∃ x y, l = [x,y] := by
  cases l with
  | nil => simp at he
  | cons x xs =>
    cases xs with
    | nil => simp at he
    | cons y ys =>
      cases ys with
      | nil => exact ⟨x,y,rfl⟩
      | cons z zs => simp at he

theorem first_nodup_H (m : Nat) : (first m H).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem first_nodup_O (m : Nat) : (first m O).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  have h : O = [3,4,5,6,7,8,9,10,11,12,13,14,15] := rfl
  rw [h]
  decide

theorem mask_of_parts (m : Nat) (hm : m < 65536) :
    m = encode (first m H ++ first m O) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_encode,List.mem_append]
  constructor
  · intro hb
    have hj : j < 16 := by
      by_cases hh : j < 16
      · exact hh
      · have hp : 65536 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ j)
        have hbad := Nat.testBit_lt_two_pow (by omega : m < 2^j)
        simp [hb] at hbad
    exact member_class m j hj hb
  · intro hj
    rcases hj with hj|hj <;> exact (List.mem_filter.mp hj).2

theorem star_candidates_cover (m h : Nat) (hs os : List Nat)
    (hm : m < 65536) (hw : wt m = 4) (hh : h < 3) (hb : m.testBit h = true)
    (Hbound : ∀ i ∈ first m H, i = h ∨ i ∈ hs)
    (Obound : ∀ i ∈ first m O, i ∈ os) :
    m ∈ starCandidates h hs os := by
  have hmem : h ∈ first m H := List.mem_filter.mpr ⟨List.mem_range.mpr hh,hb⟩
  have hp := List.length_pos_of_mem hmem
  have hsplit : 2*(first m H).length + (first m O).length = 4 := by
    rw [← wt_split]; exact hw
  by_cases hc : (first m H).length = 1
  · have ho : (first m O).length = 2 := by omega
    obtain ⟨x,hx⟩ := one_list hc
    have he : x = h := by simpa [hx,eq_comm] using hmem
    subst x
    obtain ⟨i,j,hij⟩ := two_list ho
    have hi : i ∈ os := Obound i (by simp [hij])
    have hj : j ∈ os := Obound j (by simp [hij])
    have hn : i ≠ j := by
      have hnd := first_nodup_O m
      rw [hij] at hnd
      simpa using hnd
    have em : m = 2^h ||| 2^i ||| 2^j := by
      rw [mask_of_parts m hm,hx,hij]
      simp [encode,Nat.or_assoc]
    unfold starCandidates
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    by_cases hlt : i < j
    · exact ⟨i,hi,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp [hlt]⟩,em.symm⟩⟩
    · have hji : j < i := by omega
      exact ⟨j,hj,List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hi,by simp [hji]⟩,by rw [em,Nat.or_assoc,Nat.or_comm (2^j) (2^i),← Nat.or_assoc]⟩⟩
  · have hc2 : (first m H).length = 2 := by omega
    have ho : (first m O).length = 0 := by omega
    obtain ⟨i,j,hij⟩ := two_list hc2
    have hn : i ≠ j := by
      have hnd := first_nodup_H m
      rw [hij] at hnd
      simpa using hnd
    have e : h=i ∨ h=j := by simpa [hij] using hmem
    have em : m = 2^i ||| 2^j := by
      rw [mask_of_parts m hm,hij,List.eq_nil_of_length_eq_zero ho]
      simp [encode]
    unfold starCandidates
    apply List.mem_append.mpr
    left
    rcases e with rfl | rfl
    · have hj : j ∈ hs := by
        rcases Hbound j (by simp [hij]) with he|he
        · exact False.elim (hn he.symm)
        · exact he
      exact List.mem_map.mpr ⟨j,hj,em.symm⟩
    · have hi : i ∈ hs := by
        rcases Hbound i (by simp [hij]) with he|he
        · exact False.elim (hn he)
        · exact he
      exact List.mem_map.mpr ⟨i,hi,by rw [em,Nat.or_comm]⟩

theorem repair_missing_subset (B h : Nat) :
    ∀ m ∈ missing (repair B h), m ∈ P ∧ star B h m = true := by
  intro m hm
  simp only [missing,List.mem_filter,decide_eq_true_eq] at hm
  refine ⟨hm.1,?_⟩
  cases hs : star B h m with
  | true => rfl
  | false =>
    exfalso
    apply hm.2
    simp [repair,hm.1,hs]

theorem ordinary_star_upper :
    (missing (repair 56 0)).length ≤ 47 := by
  have h := List.Nodup.length_le_of_subset (l₂ := starCandidates 0 [1,2] (List.range 10 |>.map (·+6)))
    (List.Nodup.sublist List.filter_sublist P_nodup :
      (missing (repair 56 0)).Nodup) (by
    intro m hm
    obtain ⟨hP,hs⟩ := repair_missing_subset 56 0 m hm
    simp only [star,Bool.and_eq_true,decide_eq_true_eq] at hs
    apply star_candidates_cover m 0 _ _ (mem_P hP).1 hs.1.1 (by decide) hs.2
    · intro i hi
      have hh : i < 3 := List.mem_range.mp (List.mem_filter.mp hi).1
      have e : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases e with rfl|rfl|rfl <;> simp
    · intro i hi
      have hmi := (List.mem_filter.mp hi).2
      have hoi := (List.mem_filter.mp hi).1
      simp only [O,List.mem_map,List.mem_range] at hoi
      obtain ⟨j,hj,rfl⟩ := hoi
      have hd := not_both_of_disj (a:=m) (b:=56) hs.1.2 (j+3)
      have hj3 : 3 ≤ j := by
        by_cases ht : j < 3
        · have e : j=0 ∨ j=1 ∨ j=2 := by omega
          rcases e with rfl|rfl|rfl <;> exact False.elim (hd ⟨hmi,by decide⟩)
        · omega
      exact List.mem_map.mpr ⟨j-3,List.mem_range.mpr (by omega),by omega⟩)
  have hc : (starCandidates 0 [1,2] (List.range 10 |>.map (·+6))).length = 47 := by decide
  omega

theorem heavy_star_upper :
    (missing (repair 9 1)).length ≤ 67 := by
  have h := List.Nodup.length_le_of_subset (l₂ := starCandidates 1 [2] (List.range 12 |>.map (·+4)))
    (List.Nodup.sublist List.filter_sublist P_nodup :
      (missing (repair 9 1)).Nodup) (by
    intro m hm
    obtain ⟨hP,hs⟩ := repair_missing_subset 9 1 m hm
    simp only [star,Bool.and_eq_true,decide_eq_true_eq] at hs
    apply star_candidates_cover m 1 _ _ (mem_P hP).1 hs.1.1 (by decide) hs.2
    · intro i hi
      have hh : i < 3 := List.mem_range.mp (List.mem_filter.mp hi).1
      have e : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases e with rfl|rfl|rfl
      · exact False.elim (not_both_of_disj (a:=m) (b:=9) hs.1.2 0 ⟨(List.mem_filter.mp hi).2,by decide⟩)
      · simp
      · simp
    · intro i hi
      have hmi := (List.mem_filter.mp hi).2
      have hoi := (List.mem_filter.mp hi).1
      simp only [O,List.mem_map,List.mem_range] at hoi
      obtain ⟨j,hj,rfl⟩ := hoi
      have hj1 : 1 ≤ j := by
        by_cases h0 : j = 0
        · subst j
          exact False.elim (not_both_of_disj (a:=m) (b:=9) hs.1.2 3 ⟨hmi,by decide⟩)
        · omega
      exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩)
  have hc : (starCandidates 1 [2] (List.range 12 |>.map (·+4))).length = 67 := by decide
  omega

theorem sharp_ordinary :
    No5 (repair 56 0) ∧ 56 ∈ repair 56 0 ∧ (missing (repair 56 0)).length = 47 := by
  have hno := star_repair_no5 56 0 (by decide) (by decide) (by decide)
  have hb : 56 ∈ repair 56 0 := by simp [repair]
  have h := (outside_cost (repair 56 0) 56 hb (by decide) (by simp [P]; decide) hno).1
  change 47 ≤ (missing (repair 56 0)).length at h
  exact ⟨hno,hb,by have := ordinary_star_upper; omega⟩

theorem sharp_heavy :
    No5 (repair 9 1) ∧ 9 ∈ repair 9 1 ∧ (missing (repair 9 1)).length = 67 := by
  have hno := star_repair_no5 9 1 (by decide) (by decide) (by decide)
  have hb : 9 ∈ repair 9 1 := by simp [repair]
  have h := (outside_cost (repair 9 1) 9 hb (by decide) (by simp [P]; decide) hno).2 (by decide)
  change 67 ≤ (missing (repair 9 1)).length at h
  exact ⟨hno,hb,by have := heavy_star_upper; omega⟩

theorem repair_nodup (B h : Nat) (hw : wt B = 3) : (repair B h).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.Nodup.sublist List.filter_sublist P_nodup⟩
  intro hm
  have hp := (mem_P (List.mem_filter.mp hm).1).2
  omega

theorem repair_masks (B h : Nat) (hlt : B < 65536) :
    ∀ m ∈ repair B h, m < 65536 := by
  intro m hm
  simp only [repair,List.mem_cons,List.mem_filter] at hm
  rcases hm with rfl|⟨hm,_⟩
  · exact hlt
  · exact (mem_P hm).1

theorem sharp_ordinary_attained :
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 65536) ∧
      No5 F ∧ 56 ∈ F ∧ (missing F).length = 47 :=
  ⟨repair 56 0, repair_nodup 56 0 (by decide), repair_masks 56 0 (by decide), sharp_ordinary⟩

theorem sharp_heavy_attained :
    ∃ F : List Nat, F.Nodup ∧ (∀ m ∈ F, m < 65536) ∧
      No5 F ∧ 9 ∈ F ∧ (missing F).length = 67 :=
  ⟨repair 9 1, repair_nodup 9 1 (by decide), repair_masks 9 1 (by decide), sharp_heavy⟩

#print axioms sharp_ordinary_attained
#print axioms sharp_heavy_attained
#print axioms sharp_ordinary
#print axioms sharp_heavy
end KleitmanE165Cert

