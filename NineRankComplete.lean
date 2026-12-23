module
public import NineRankGroup00
public import NineRankGroup01
public import NineRankGroup02
public import NineRankGroup03
public import NineRankGroup04
public import NineRankGroup05
public import NineRankGroup06
public import NineRankGroup07
public import NineRankGroup08
public import NineRankGroup09
public import NineRankGroup10
public import NineRankGroup11
public import NineRankGroup12
public import NineRankGroup13
public import NineRankGroup14
public import NineRankGroup15
public import NineRankGroup16
public import NineRankGroup17
public import NineRankGroup18
public import NineRankGroup19
public import NineRankGroup20
public import NineRankGroup21
public import NineRankGroup22
public import NineRankGroup23
public import NineRankGroup24
public import NineRankGroup25
public import NineRankGroup26
public import NineRankGroup27
public import NineRankGroup28
public import NineRankGroup29
public import NineRankGroup30
public import NineRankGroup31
public import NineRankGroup32
public import NineRankGroup33
public import NineRankGroup34
public import NineRankGroup35
@[expose] public section
namespace NinePiles
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem all_shards : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ∀ p ∈ shard a b c, ∃ t, rowOK p t := by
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
theorem allRankCoverage : rankCoverage := coverage_from_shard_sound all_shards

theorem exact19 (B : ℤ) (r : ℕ) (hb : 19 ≤ B) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := exact19_of_coverage allRankCoverage B r hb hr

theorem exact_from171 (N : ℤ) (hn : 171 ≤ N) :
    IsLeast (payout N) (predicted N) := by
  let B := N / 9
  let r := (N % 9).toNat
  have hb : 19 ≤ B := by dsimp [B]; omega
  have hr : r < 9 := by dsimp [r]; omega
  have he : 9*B+(r:ℤ) = N := by dsimp [B,r]; omega
  simpa only [he] using exact19 B r hb hr

#print axioms allRankCoverage
#print axioms exact19
#print axioms exact_from171
end NinePiles
