/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import Transport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanLocalStability

def H : List Nat := List.range 3
def O : List Nat := (List.range 13).map (fun i => i+3)
def first (b : Nat) (l : List Nat) := l.filter (fun i => b.testBit i)
def reorder (b : Nat) (l : List Nat) := first b l ++ l.filter (fun i => !b.testBit i)
def order (b : Nat) := reorder b H ++ reorder b O
def f (b i : Nat) : Nat := if hi : i < (order b).length then (order b)[i] else 0

theorem reorder_perm (b : Nat) (l : List Nat) : (reorder b l).Perm l :=
  List.filter_append_perm _ _

theorem h_o : H ++ O = List.range 16 := by decide

theorem order_perm (b : Nat) : (order b).Perm (List.range 16) := by
  rw [← h_o]
  exact (reorder_perm b H).append (reorder_perm b O)

theorem order_length (b : Nat) : (order b).length = 16 := by
  rw [(order_perm b).length_eq,List.length_range]

theorem f_get (b i : Nat) (hi : i < 16) :
    f b i = (order b)[i]'(by rw [order_length]; exact hi) := by
  simp [f, order_length, hi]

theorem f_lt (b i : Nat) (hi : i < 16) : f b i < 16 := by
  rw [f_get b i hi]
  exact List.mem_range.mp ((order_perm b).mem_iff.mp (List.getElem_mem _))

theorem f_inj (b i j : Nat) (hi : i < 16) (hj : j < 16) (he : f b i = f b j) : i = j := by
  rw [f_get b i hi,f_get b j hj] at he
  exact ((order_perm b).symm.nodup List.nodup_range).getElem_inj.mp he

theorem reorder_h_length (b : Nat) : (reorder b H).length = 3 := by
  rw [(reorder_perm b H).length_eq]
  rfl

theorem f_class (b i : Nat) (hi : i < 16) : f b i < 3 ↔ i < 3 := by
  rw [f_get b i hi]
  by_cases h : i < 3
  · have h' : i < (reorder b H).length := by rwa [reorder_h_length]
    have he : (order b)[i]'(by rw [order_length]; exact hi) = (reorder b H)[i] := List.getElem_append_left h'
    rw [he]
    have hm : (reorder b H)[i] ∈ H := (reorder_perm b H).mem_iff.mp (List.getElem_mem h')
    simp only [H,List.mem_range] at hm
    exact iff_of_true hm h
  · have h' : (reorder b H).length ≤ i := by rw [reorder_h_length]; omega
    have hi' : i - (reorder b H).length < (reorder b O).length := by
      have hh : (order b).length = (reorder b H).length + (reorder b O).length := by simp [order]
      rw [order_length, reorder_h_length] at hh
      rw [reorder_h_length]
      omega
    have he : (order b)[i]'(by rw [order_length]; exact hi) =
        (reorder b O)[i-(reorder b H).length] := List.getElem_append_right h'
    rw [he]
    have hm : (reorder b O)[i-(reorder b H).length] ∈ O :=
      (reorder_perm b O).mem_iff.mp (List.getElem_mem hi')
    simp only [O,List.mem_map,List.mem_range] at hm
    obtain ⟨j,_,he⟩ := hm
    change j+3 = (reorder b O)[i-(reorder b H).length] at he
    omega

theorem pc_split (b : Nat) : pc b = (first b H).length + (first b O).length := by
  unfold pc first
  rw [← h_o,List.filter_append,List.length_append]

theorem pc_heavy (b : Nat) : pc (b &&& 7) = (first b H).length := by
  rw [pc_split]
  have h : first (b &&& 7) H = first b H := by
    unfold first
    apply List.filter_congr
    intro i hi
    have hi' : i < 3 := List.mem_range.mp hi
    simp [Nat.testBit_and,bit_seven,hi']
  have ho : first (b &&& 7) O = [] := by
    unfold first
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp only [O,List.mem_map,List.mem_range] at hi
    obtain ⟨j,_,rfl⟩ := hi
    simp [Nat.testBit_and,bit_seven]
  rw [h,ho]
  simp

theorem wt_split (b : Nat) : wt b = 2*(first b H).length + (first b O).length := by
  unfold wt
  rw [pc_split,pc_heavy]
  omega

theorem heavy_index (b j : Nat) (hj : j ∈ first b H) :
    ∃ i, i < (first b H).length ∧ i < 3 ∧ f b i = j := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hj
  have hi3 : i < 3 := by
    have hh := List.length_filter_le (fun i => b.testBit i) H
    change (first b H).length ≤ 3 at hh
    omega
  have hix : i < 16 := by omega
  refine ⟨i,hi,hi3,?_⟩
  rw [f_get b i hix]
  have h1 : i < (reorder b H).length := by rw [reorder_h_length]; exact hi3
  have e1 : (order b)[i]'(by rw [order_length]; exact hix) = (reorder b H)[i] := List.getElem_append_left h1
  rw [e1]
  have e2 : (reorder b H)[i] = (first b H)[i] := List.getElem_append_left hi
  rw [e2,he]

theorem ordinary_index (b j : Nat) (hj : j ∈ first b O) :
    ∃ i, i < (first b O).length ∧ i < 13 ∧ f b (i+3) = j := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hj
  have hi13 : i < 13 := by
    have hh := List.length_filter_le (fun i => b.testBit i) O
    change (first b O).length ≤ 13 at hh
    omega
  have hix : i+3 < 16 := by omega
  refine ⟨i,hi,hi13,?_⟩
  rw [f_get b (i+3) hix]
  have h1 : (reorder b H).length ≤ i+3 := by rw [reorder_h_length]; omega
  have hi' : i < (reorder b O).length := by
    have hl := (reorder_perm b O).length_eq
    change (reorder b O).length = 13 at hl
    omega
  have e1 : (order b)[i+3]'(by rw [order_length]; exact hix) =
      (reorder b O)[i+3-(reorder b H).length]'(by rw [reorder_h_length]; simpa using hi') :=
    List.getElem_append_right h1
  rw [e1]
  simp only [reorder_h_length, Nat.add_sub_cancel] 
  have e2 : (reorder b O)[i] = (first b O)[i] := List.getElem_append_left hi
  rw [e2,he]

theorem member_class (b j : Nat) (hj : j < 16) (hb : b.testBit j = true) :
    j ∈ first b H ∨ j ∈ first b O := by
  have hm : j ∈ H ++ O := by rw [h_o]; exact List.mem_range.mpr hj
  rw [List.mem_append] at hm
  rcases hm with hh | ho
  · exact Or.inl (List.mem_filter.mpr ⟨hh,hb⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨ho,hb⟩)

theorem ordinary_sub (b : Nat) (hb : b < 65536)
    (hh : (first b H).length = 0) (ho : (first b O).length ≤ 3) :
    b &&& liftMask (f b) 56 = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases h : b.testBit j with
  | false => rfl
  | true =>
    have hj : j < 16 := by
      by_cases hn : j < 16
      · exact hn
      · have hp : 65536 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ j)
        have hbad := Nat.testBit_lt_two_pow (by omega : b < 2^j)
        simp [h] at hbad
    rcases member_class b j hj h with hm | hm
    · have e := List.length_pos_of_mem hm
      omega
    · obtain ⟨i,hi,hi13,he⟩ := ordinary_index b j hm
      have h56 : ∀ i < 3, (56 : Nat).testBit (i+3) = true := by
        intro i hi
        have h' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h' with rfl | rfl | rfl <;> decide
      have hbit := (bit_lift (f b) 56 j).mpr ⟨i+3,by omega,h56 i (by omega),he⟩
      simp [hbit]

theorem heavy_sub (b : Nat) (hb : b < 65536)
    (hh : (first b H).length ≤ 1) (ho : (first b O).length ≤ 1) :
    b &&& liftMask (f b) 9 = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases h : b.testBit j with
  | false => rfl
  | true =>
    have hj : j < 16 := by
      by_cases hn : j < 16
      · exact hn
      · have hp : 65536 ≤ 2^j := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ j)
        have hbad := Nat.testBit_lt_two_pow (by omega : b < 2^j)
        simp [h] at hbad
    rcases member_class b j hj h with hm | hm
    · obtain ⟨i,hi,hi3,he⟩ := heavy_index b j hm
      have hi0 : i = 0 := by omega
      subst i
      have hbit := (bit_lift (f b) 9 j).mpr ⟨0,by decide,by decide,he⟩
      simp [hbit]
    · obtain ⟨i,hi,hi13,he⟩ := ordinary_index b j hm
      have hi0 : i = 0 := by omega
      subst i
      have hbit := (bit_lift (f b) 9 j).mpr ⟨3,by decide,by decide,he⟩
      simp [hbit]

/-- Every outside member of a five-matching-free family costs at least 47
members of the extremal weight family; a member containing a heavy point
costs at least 67. No shifting or monotonicity hypotheses. -/
theorem outside_cost (F : List Nat) (b : Nat) (hb : b ∈ F)
    (hlt : b < 65536) (hout : wt b < 4) (hno : No5 F) :
    47 ≤ (P.filter (fun m => decide (m ∉ F))).length ∧
    (0 < (first b H).length → 67 ≤ (P.filter (fun m => decide (m ∉ F))).length) := by
  rw [wt_split] at hout
  by_cases hh : (first b H).length = 0
  · have ho : (first b O).length ≤ 3 := by omega
    exact ⟨ordinary_transport F b hb hno (f b) (f_lt b) (f_inj b) (f_class b)
      (ordinary_sub b hlt hh ho), by omega⟩
  · have h1 : (first b H).length ≤ 1 := by omega
    have ho : (first b O).length ≤ 1 := by omega
    have h := heavy_transport F b hb hno (f b) (f_lt b) (f_inj b) (f_class b)
      (heavy_sub b hlt h1 ho)
    exact ⟨by omega,fun _ => h⟩

#print axioms outside_cost

end KleitmanLocalStability

