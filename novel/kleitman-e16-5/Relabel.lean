/- Copyright (c) 2026 Svyable. Released under Apache-2.0. -/
import LocalStability

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KleitmanLocalStability

def positions (m : Nat) := (List.range 16).filter (fun i => m.testBit i)
def encode (l : List Nat) : Nat := l.foldr (fun i a => 2^i ||| a) 0
def liftMask (f : Nat → Nat) (m : Nat) := encode ((positions m).map f)

theorem bit_encode (l : List Nat) (j : Nat) : (encode l).testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [encode]
  | cons i l ih =>
    simp only [encode, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [← ih]
    exact or_congr eq_comm Iff.rfl

theorem bit_lift (f : Nat → Nat) (m j : Nat) :
    (liftMask f m).testBit j = true ↔ ∃ i, i < 16 ∧ m.testBit i = true ∧ f i = j := by
  rw [liftMask, bit_encode, List.mem_map]
  simp only [positions, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i,⟨hi,hm⟩,hf⟩
    exact ⟨i,hi,hm,hf⟩
  · rintro ⟨i,hi,hm,hf⟩
    exact ⟨i,⟨hi,hm⟩,hf⟩

theorem lift_lt (f : Nat → Nat) (m : Nat) (hf : ∀ i < 16, f i < 16) :
    liftMask f m < 65536 := by
  change liftMask f m < 2 ^ 16
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h : (liftMask f m).testBit i = true
  · obtain ⟨j,hj,_,he⟩ := (bit_lift f m i).mp h
    have := hf j hj
    omega
  · cases h' : (liftMask f m).testBit i <;> simp_all

theorem lift_bit_at (f : Nat → Nat) (m i : Nat) (hi : i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j) :
    (liftMask f m).testBit (f i) = m.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_lift]
  constructor
  · rintro ⟨j,hj,hm,he⟩
    have := hinj j i hj hi he
    simpa [this] using hm
  · intro hm
    exact ⟨i,hi,hm,rfl⟩

theorem lift_inj (f : Nat → Nat) (a b : Nat)
    (ha : a < 65536) (hb : b < 65536)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (h : liftMask f a = liftMask f b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · rw [← lift_bit_at f a i hi hinj, ← lift_bit_at f b i hi hinj, h]
  · have hpow : 65536 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ i)
    rw [Nat.testBit_lt_two_pow (by omega : a < 2^i),
      Nat.testBit_lt_two_pow (by omega : b < 2^i)]

theorem lift_disj (f : Nat → Nat) {a b : Nat}
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (h : Disj a b) : Disj (liftMask f a) (liftMask f b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases ha : (liftMask f a).testBit i = true
  · obtain ⟨j,hj,haj,hfi⟩ := (bit_lift f a i).mp ha
    by_cases hb : (liftMask f b).testBit i = true
    · obtain ⟨k,hk,hbk,hfk⟩ := (bit_lift f b i).mp hb
      have he : j = k := hinj j k hj hk (hfi.trans hfk.symm)
      have hx : (a &&& b).testBit j = true := by rw [Nat.testBit_and,haj,he,hbk]; rfl
      unfold Disj at h
      rw [h] at hx
      simp at hx
    · cases hx : (liftMask f b).testBit i <;> simp_all
  · cases hx : (liftMask f a).testBit i <;> simp_all

theorem positions_nodup (m : Nat) : (positions m).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem positions_relabel (f : Nat → Nat) (m : Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j) :
    (positions (liftMask f m)).Perm ((positions m).map f) := by
  have hmap : ((positions m).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply (List.pairwise_iff_getElem).mpr
    intro i j hi hj hij he
    have hmi : (positions m)[i] ∈ positions m := List.getElem_mem hi
    have hmj : (positions m)[j] ∈ positions m := List.getElem_mem hj
    have hx : (positions m)[i] < 16 := List.mem_range.mp (List.mem_filter.mp hmi).1
    have hy : (positions m)[j] < 16 := List.mem_range.mp (List.mem_filter.mp hmj).1
    exact (List.pairwise_iff_getElem.mp (positions_nodup m) i j hi hj hij) (hinj _ _ hx hy he)
  apply (List.perm_ext_iff_of_nodup (positions_nodup _) hmap).mpr
  intro j
  simp only [positions,List.mem_filter,List.mem_range,List.mem_map]
  rw [bit_lift]
  constructor
  · rintro ⟨_,i,hi,hm,he⟩
    exact ⟨i,⟨hi,hm⟩,he⟩
  · rintro ⟨i,⟨hi,hm⟩,he⟩
    exact ⟨by simpa [← he] using hf i hi, i,hi,hm,he⟩

theorem pc_lift (f : Nat → Nat) (m : Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j) :
    pc (liftMask f m) = pc m := by
  change (positions (liftMask f m)).length = (positions m).length
  rw [(positions_relabel f m hf hinj).length_eq,List.length_map]

theorem bit_seven (i : Nat) : (7 : Nat).testBit i = decide (i < 3) := by
  change (2^3-1 : Nat).testBit i = _
  exact Nat.testBit_two_pow_sub_one 3 i

theorem lift_and7 (f : Nat → Nat) (m : Nat) (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3)) :
    liftMask f (m &&& 7) = liftMask f m &&& 7 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_and, Bool.and_eq_true, bit_seven, decide_eq_true_eq, bit_lift]
  constructor
  · rintro ⟨i,hi,⟨hm,hi3⟩,he⟩
    exact ⟨⟨i,hi,hm,he⟩,he ▸ (hf3 i hi).mpr hi3⟩
  · rintro ⟨⟨i,hi,hm,he⟩,hj⟩
    exact ⟨i,hi,⟨hm,(hf3 i hi).mp (he.symm ▸ hj)⟩,he⟩

theorem wt_lift (f : Nat → Nat) (m : Nat)
    (hf : ∀ i < 16, f i < 16)
    (hinj : ∀ i j, i < 16 → j < 16 → f i = f j → i = j)
    (hf3 : ∀ i < 16, (f i < 3) ↔ (i < 3)) :
    wt (liftMask f m) = wt m := by
  unfold wt
  rw [← lift_and7 f m hf3,pc_lift f m hf hinj,pc_lift f (m &&& 7) hf hinj]

end KleitmanLocalStability

