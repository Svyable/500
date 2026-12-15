import E17Defs
import E17Count0
import E17Count1
import E17Count2
import E17Count3
import E17Count4
import E17Count5
import E17Count6
import E17Count7
import E17Count8
import E17Count9
import E17Count10
import E17Count11
import E17Count12
import E17Count13
import E17Count14
import E17Count15

set_option maxRecDepth 1000000

namespace E17

theorem countDepth2_succ (a b d e : Nat) (hb : b = a + 2 ^ d)
    (he : e = d + 1) :
    countDepth2 a e =
      ((countDepth2 a d).1 + (countDepth2 b d).1,
       (countDepth2 a d).2 + (countDepth2 b d).2) := by
  rw [hb, he]; simp only [countDepth2]

theorem countCheck_true : countDepth2 0 17 = (121670, 128888) := by
  have h13_0 := countDepth2_succ 0 8192 13 14 (by decide) (by decide)
  rw [countChunk0, countChunk1] at h13_0
  have h13_1 := countDepth2_succ 16384 24576 13 14 (by decide) (by decide)
  rw [countChunk2, countChunk3] at h13_1
  have h13_2 := countDepth2_succ 32768 40960 13 14 (by decide) (by decide)
  rw [countChunk4, countChunk5] at h13_2
  have h13_3 := countDepth2_succ 49152 57344 13 14 (by decide) (by decide)
  rw [countChunk6, countChunk7] at h13_3
  have h13_4 := countDepth2_succ 65536 73728 13 14 (by decide) (by decide)
  rw [countChunk8, countChunk9] at h13_4
  have h13_5 := countDepth2_succ 81920 90112 13 14 (by decide) (by decide)
  rw [countChunk10, countChunk11] at h13_5
  have h13_6 := countDepth2_succ 98304 106496 13 14 (by decide) (by decide)
  rw [countChunk12, countChunk13] at h13_6
  have h13_7 := countDepth2_succ 114688 122880 13 14 (by decide) (by decide)
  rw [countChunk14, countChunk15] at h13_7
  have h14_0 := countDepth2_succ 0 16384 14 15 (by decide) (by decide)
  rw [h13_0, h13_1] at h14_0
  have h14_1 := countDepth2_succ 32768 49152 14 15 (by decide) (by decide)
  rw [h13_2, h13_3] at h14_1
  have h14_2 := countDepth2_succ 65536 81920 14 15 (by decide) (by decide)
  rw [h13_4, h13_5] at h14_2
  have h14_3 := countDepth2_succ 98304 114688 14 15 (by decide) (by decide)
  rw [h13_6, h13_7] at h14_3
  have h15_0 := countDepth2_succ 0 32768 15 16 (by decide) (by decide)
  rw [h14_0, h14_1] at h15_0
  have h15_1 := countDepth2_succ 65536 98304 15 16 (by decide) (by decide)
  rw [h14_2, h14_3] at h15_1
  have h16_0 := countDepth2_succ 0 65536 16 17 (by decide) (by decide)
  rw [h15_0, h15_1] at h16_0
  exact h16_0

theorem largeMasks_length : largeMasks.length = 121670 := by
  have hcount := congrArg Prod.fst countCheck_true
  rw [countDepth2_fst] at hcount
  have h17 : (2 : Nat) ^ 17 = 131072 := by decide
  rw [h17] at hcount
  simp only [Nat.zero_add] at hcount
  have hfilter : (List.range 131072).filter
        (fun m => decide (6 ≤ pcFast m)) =
      (List.range 131072).filter (fun m => decide (6 ≤ pc m)) := by
    apply List.filter_congr
    intro m hm
    rw [pcFast_eq_pc (List.mem_range.mp hm)]
  unfold largeMasks
  rw [← hfilter]
  exact hcount

theorem P_length : P.length = 128888 := by
  have hcount := congrArg Prod.snd countCheck_true
  rw [countDepth2_snd] at hcount
  have h17 : (2 : Nat) ^ 17 = 131072 := by decide
  rw [h17] at hcount
  simp only [Nat.zero_add] at hcount
  have hfilter : (List.range 131072).filter
        (fun m => decide (5 ≤ pcFast m + pcFast (m &&& 3))) =
      (List.range 131072).filter
        (fun m => decide (5 ≤ pc m + pc (m &&& 3))) := by
    apply List.filter_congr
    intro m hm
    have hm17 : m < 131072 := List.mem_range.mp hm
    rw [pcFast_eq_pc hm17,
      pcFast_eq_pc (by have h := Nat.and_le_right (n := m) (m := 3); omega)]
  unfold P
  rw [← hfilter]
  exact hcount

end E17
