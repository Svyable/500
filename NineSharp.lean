module
public import SharpGroup00
public import SharpGroup01
public import SharpGroup02
public import SharpGroup03
public import SharpGroup04
public import SharpGroup05
public import SharpGroup06
public import SharpGroup07
public import SharpGroup08
public import SharpGroup09
public import SharpGroup10
public import SharpGroup11
public import SharpGroup12
public import SharpGroup13
public import SharpGroup14
public import SharpGroup15
public import SharpGroup16
public import SharpGroup17
public import SharpGroup18
public import SharpGroup19
public import SharpGroup20
public import SharpGroup21
public import SharpGroup22
public import SharpGroup23
public import SharpGroup24
public import SharpGroup25
public import SharpGroup26
public import SharpGroup27
public import SharpGroup28
public import SharpGroup29
public import SharpGroup30
public import SharpGroup31
public import SharpGroup32
public import SharpGroup33
public import SharpGroup34
public import SharpGroup35
@[expose] public section
namespace NinePiles.Sharp
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_shards : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ∀ p ∈ shard a b c, ∃ t, OK p t := by
  intro a b c hab hac hbc
  fin_cases a
  · fin_cases b
    · exact (hab rfl).elim
    · exact group01_sound c hac hbc
    · exact group02_sound c hac hbc
    · exact group03_sound c hac hbc
    · exact group04_sound c hac hbc
    · exact group05_sound c hac hbc
    · exact group06_sound c hac hbc
    · exact group07_sound c hac hbc
    · exact group08_sound c hac hbc
  · fin_cases b
    · exact group10_sound c hac hbc
    · exact (hab rfl).elim
    · exact group12_sound c hac hbc
    · exact group13_sound c hac hbc
    · exact group14_sound c hac hbc
    · exact group15_sound c hac hbc
    · exact group16_sound c hac hbc
    · exact group17_sound c hac hbc
    · exact group18_sound c hac hbc
  · fin_cases b
    · exact group20_sound c hac hbc
    · exact group21_sound c hac hbc
    · exact (hab rfl).elim
    · exact group23_sound c hac hbc
    · exact group24_sound c hac hbc
    · exact group25_sound c hac hbc
    · exact group26_sound c hac hbc
    · exact group27_sound c hac hbc
    · exact group28_sound c hac hbc
  · fin_cases b
    · exact group30_sound c hac hbc
    · exact group31_sound c hac hbc
    · exact group32_sound c hac hbc
    · exact (hab rfl).elim
    · exact group34_sound c hac hbc
    · exact group35_sound c hac hbc
    · exact group36_sound c hac hbc
    · exact group37_sound c hac hbc
    · exact group38_sound c hac hbc
  · fin_cases b
    · exact group40_sound c hac hbc
    · exact group41_sound c hac hbc
    · exact group42_sound c hac hbc
    · exact group43_sound c hac hbc
    · exact (hab rfl).elim
    · exact group45_sound c hac hbc
    · exact group46_sound c hac hbc
    · exact group47_sound c hac hbc
    · exact group48_sound c hac hbc
  · fin_cases b
    · exact group50_sound c hac hbc
    · exact group51_sound c hac hbc
    · exact group52_sound c hac hbc
    · exact group53_sound c hac hbc
    · exact group54_sound c hac hbc
    · exact (hab rfl).elim
    · exact group56_sound c hac hbc
    · exact group57_sound c hac hbc
    · exact group58_sound c hac hbc
  · fin_cases b
    · exact group60_sound c hac hbc
    · exact group61_sound c hac hbc
    · exact group62_sound c hac hbc
    · exact group63_sound c hac hbc
    · exact group64_sound c hac hbc
    · exact group65_sound c hac hbc
    · exact (hab rfl).elim
    · exact group67_sound c hac hbc
    · exact group68_sound c hac hbc
  · fin_cases b
    · exact group70_sound c hac hbc
    · exact group71_sound c hac hbc
    · exact group72_sound c hac hbc
    · exact group73_sound c hac hbc
    · exact group74_sound c hac hbc
    · exact group75_sound c hac hbc
    · exact group76_sound c hac hbc
    · exact (hab rfl).elim
    · exact group78_sound c hac hbc
  · fin_cases b
    · exact group80_sound c hac hbc
    · exact group81_sound c hac hbc
    · exact group82_sound c hac hbc
    · exact group83_sound c hac hbc
    · exact group84_sound c hac hbc
    · exact group85_sound c hac hbc
    · exact group86_sound c hac hbc
    · exact group87_sound c hac hbc
    · exact (hab rfl).elim
theorem coverage : Complete := all_shards

theorem exact_from66 (N : ℤ) (hn : 66 ≤ N) :
    IsLeast (payout N) (predicted N) := exactTotal coverage N hn

theorem uniform_threshold (B : ℤ) :
    (∀ N : ℤ, 9*B ≤ N → IsLeast (payout N) (predicted N)) ↔ 8 ≤ B :=
  sharpThreshold coverage B

theorem exact_start (M : ℤ) :
    (∀ N : ℤ, M ≤ N → IsLeast (payout N) (predicted N)) ↔ 66 ≤ M := by
  constructor
  · intro H
    by_contra! bad
    exact predicted65_false (H 65 (by omega))
  · exact fun h N hn => exact_from66 N (h.trans hn)

#print axioms coverage
#print axioms exact_from66
#print axioms uniform_threshold
#print axioms exact_start
end NinePiles.Sharp
