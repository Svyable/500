import E18Count0
import E18Count1
import E18Count2
import E18Count3
import E18Count4
import E18Count5
import E18Count6
import E18Count7
import E18Count8
import E18Count9
import E18Count10
import E18Count11
import E18Count12
import E18Count13
import E18Count14
import E18Count15
import E18Count16
import E18Count17
import E18Count18
import E18Count19
import E18Count20
import E18Count21
import E18Count22
import E18Count23
import E18Count24
import E18Count25
import E18Count26
import E18Count27
import E18Count28
import E18Count29
import E18Count30
import E18Count31
import E18Defs

set_option maxRecDepth 1000000

namespace E18

theorem countDepth2_succ (a b d e : Nat) (hb : b = a + 2 ^ d)
    (he : e = d + 1) :
    countDepth2 a e =
      ((countDepth2 a d).1 + (countDepth2 b d).1,
       (countDepth2 a d).2 + (countDepth2 b d).2) := by
  rw [hb, he]; simp only [countDepth2]

theorem countCheck_true : countDepth2 0 18 = (249528, 258776) := by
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
  have h13_8 := countDepth2_succ 131072 139264 13 14 (by decide) (by decide)
  rw [countChunk16, countChunk17] at h13_8
  have h13_9 := countDepth2_succ 147456 155648 13 14 (by decide) (by decide)
  rw [countChunk18, countChunk19] at h13_9
  have h13_10 := countDepth2_succ 163840 172032 13 14 (by decide) (by decide)
  rw [countChunk20, countChunk21] at h13_10
  have h13_11 := countDepth2_succ 180224 188416 13 14 (by decide) (by decide)
  rw [countChunk22, countChunk23] at h13_11
  have h13_12 := countDepth2_succ 196608 204800 13 14 (by decide) (by decide)
  rw [countChunk24, countChunk25] at h13_12
  have h13_13 := countDepth2_succ 212992 221184 13 14 (by decide) (by decide)
  rw [countChunk26, countChunk27] at h13_13
  have h13_14 := countDepth2_succ 229376 237568 13 14 (by decide) (by decide)
  rw [countChunk28, countChunk29] at h13_14
  have h13_15 := countDepth2_succ 245760 253952 13 14 (by decide) (by decide)
  rw [countChunk30, countChunk31] at h13_15
  have h14_0 := countDepth2_succ 0 16384 14 15 (by decide) (by decide)
  rw [h13_0, h13_1] at h14_0
  have h14_1 := countDepth2_succ 32768 49152 14 15 (by decide) (by decide)
  rw [h13_2, h13_3] at h14_1
  have h14_2 := countDepth2_succ 65536 81920 14 15 (by decide) (by decide)
  rw [h13_4, h13_5] at h14_2
  have h14_3 := countDepth2_succ 98304 114688 14 15 (by decide) (by decide)
  rw [h13_6, h13_7] at h14_3
  have h14_4 := countDepth2_succ 131072 147456 14 15 (by decide) (by decide)
  rw [h13_8, h13_9] at h14_4
  have h14_5 := countDepth2_succ 163840 180224 14 15 (by decide) (by decide)
  rw [h13_10, h13_11] at h14_5
  have h14_6 := countDepth2_succ 196608 212992 14 15 (by decide) (by decide)
  rw [h13_12, h13_13] at h14_6
  have h14_7 := countDepth2_succ 229376 245760 14 15 (by decide) (by decide)
  rw [h13_14, h13_15] at h14_7
  have h15_0 := countDepth2_succ 0 32768 15 16 (by decide) (by decide)
  rw [h14_0, h14_1] at h15_0
  have h15_1 := countDepth2_succ 65536 98304 15 16 (by decide) (by decide)
  rw [h14_2, h14_3] at h15_1
  have h15_2 := countDepth2_succ 131072 163840 15 16 (by decide) (by decide)
  rw [h14_4, h14_5] at h15_2
  have h15_3 := countDepth2_succ 196608 229376 15 16 (by decide) (by decide)
  rw [h14_6, h14_7] at h15_3
  have h16_0 := countDepth2_succ 0 65536 16 17 (by decide) (by decide)
  rw [h15_0, h15_1] at h16_0
  have h16_1 := countDepth2_succ 131072 196608 16 17 (by decide) (by decide)
  rw [h15_2, h15_3] at h16_1
  have h17_0 := countDepth2_succ 0 131072 17 18 (by decide) (by decide)
  rw [h16_0, h16_1] at h17_0
  exact h17_0

theorem largeMasks_length : largeMasks.length = 249528 := by
  have hcount := congrArg Prod.fst countCheck_true
  rw [countDepth2_fst] at hcount
  have h18 : (2 : Nat) ^ 18 = 262144 := by decide
  rw [h18] at hcount
  simp only [Nat.zero_add] at hcount
  have hfilter : (List.range 262144).filter
        (fun m => decide (6 ≤ pcFast m)) =
      (List.range 262144).filter (fun m => decide (6 ≤ pc m)) := by
    apply List.filter_congr
    intro m hm
    rw [pcFast_eq_pc (List.mem_range.mp hm)]
  unfold largeMasks
  rw [← hfilter]
  exact hcount

theorem P_length : P.length = 258776 := by
  have hcount := congrArg Prod.snd countCheck_true
  rw [countDepth2_snd] at hcount
  have h18 : (2 : Nat) ^ 18 = 262144 := by decide
  rw [h18] at hcount
  simp only [Nat.zero_add] at hcount
  have hfilter : (List.range 262144).filter
        (fun m => decide (5 ≤ pcFast m + pcFast (m &&& 1))) =
      (List.range 262144).filter
        (fun m => decide (5 ≤ pc m + pc (m &&& 1))) := by
    apply List.filter_congr
    intro m hm
    have hm18 : m < 262144 := List.mem_range.mp hm
    rw [pcFast_eq_pc hm18,
      pcFast_eq_pc (by have h := Nat.and_le_right (n := m) (m := 1); omega)]
  unfold P
  rw [← hfilter]
  exact hcount

end E18
