/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveKernel
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def prefix0 : List (List (List ℕ×ℕ)) := [(block0.take 1)]
theorem prefix0_ok : prefix0.flatten=catalog.take 1 := by decide +kernel
def prefix1 : List (List (List ℕ×ℕ)) := [(block0.take 2)]
theorem prefix1_ok : prefix1.flatten=catalog.take 2 := by decide +kernel
def prefix2 : List (List (List ℕ×ℕ)) := [(block0.take 3)]
theorem prefix2_ok : prefix2.flatten=catalog.take 3 := by decide +kernel
def prefix3 : List (List (List ℕ×ℕ)) := [(block0.take 4)]
theorem prefix3_ok : prefix3.flatten=catalog.take 4 := by decide +kernel
def prefix4 : List (List (List ℕ×ℕ)) := [(block0.take 5)]
theorem prefix4_ok : prefix4.flatten=catalog.take 5 := by decide +kernel
def prefix5 : List (List (List ℕ×ℕ)) := [(block0.take 6)]
theorem prefix5_ok : prefix5.flatten=catalog.take 6 := by decide +kernel
def prefix6 : List (List (List ℕ×ℕ)) := [(block0.take 7)]
theorem prefix6_ok : prefix6.flatten=catalog.take 7 := by decide +kernel
def prefix7 : List (List (List ℕ×ℕ)) := [block0]
theorem prefix7_ok : prefix7.flatten=catalog.take 8 := by decide +kernel
def prefix8 : List (List (List ℕ×ℕ)) := [block0,(block1.take 1)]
theorem prefix8_ok : prefix8.flatten=catalog.take 9 := by decide +kernel
def prefix9 : List (List (List ℕ×ℕ)) := [block0,(block1.take 2)]
theorem prefix9_ok : prefix9.flatten=catalog.take 10 := by decide +kernel
def prefix10 : List (List (List ℕ×ℕ)) := [block0,(block1.take 3)]
theorem prefix10_ok : prefix10.flatten=catalog.take 11 := by decide +kernel
def prefix11 : List (List (List ℕ×ℕ)) := [block0,(block1.take 4)]
theorem prefix11_ok : prefix11.flatten=catalog.take 12 := by decide +kernel
def prefix12 : List (List (List ℕ×ℕ)) := [block0,(block1.take 5)]
theorem prefix12_ok : prefix12.flatten=catalog.take 13 := by decide +kernel
def prefix13 : List (List (List ℕ×ℕ)) := [block0,(block1.take 6)]
theorem prefix13_ok : prefix13.flatten=catalog.take 14 := by decide +kernel
def prefix14 : List (List (List ℕ×ℕ)) := [block0,(block1.take 7)]
theorem prefix14_ok : prefix14.flatten=catalog.take 15 := by decide +kernel
def prefix15 : List (List (List ℕ×ℕ)) := [block0,block1]
theorem prefix15_ok : prefix15.flatten=catalog.take 16 := by decide +kernel
def prefix16 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 1)]
theorem prefix16_ok : prefix16.flatten=catalog.take 17 := by decide +kernel
def prefix17 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 2)]
theorem prefix17_ok : prefix17.flatten=catalog.take 18 := by decide +kernel
def prefix18 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 3)]
theorem prefix18_ok : prefix18.flatten=catalog.take 19 := by decide +kernel
def prefix19 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 4)]
theorem prefix19_ok : prefix19.flatten=catalog.take 20 := by decide +kernel
def prefix20 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 5)]
theorem prefix20_ok : prefix20.flatten=catalog.take 21 := by decide +kernel
def prefix21 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 6)]
theorem prefix21_ok : prefix21.flatten=catalog.take 22 := by decide +kernel
def prefix22 : List (List (List ℕ×ℕ)) := [block0,block1,(block2.take 7)]
theorem prefix22_ok : prefix22.flatten=catalog.take 23 := by decide +kernel
def prefix23 : List (List (List ℕ×ℕ)) := [block0,block1,block2]
theorem prefix23_ok : prefix23.flatten=catalog.take 24 := by decide +kernel
def prefix24 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 1)]
theorem prefix24_ok : prefix24.flatten=catalog.take 25 := by decide +kernel
def prefix25 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 2)]
theorem prefix25_ok : prefix25.flatten=catalog.take 26 := by decide +kernel
def prefix26 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 3)]
theorem prefix26_ok : prefix26.flatten=catalog.take 27 := by decide +kernel
def prefix27 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 4)]
theorem prefix27_ok : prefix27.flatten=catalog.take 28 := by decide +kernel
def prefix28 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 5)]
theorem prefix28_ok : prefix28.flatten=catalog.take 29 := by decide +kernel
def prefix29 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 6)]
theorem prefix29_ok : prefix29.flatten=catalog.take 30 := by decide +kernel
def prefix30 : List (List (List ℕ×ℕ)) := [block0,block1,block2,(block3.take 7)]
theorem prefix30_ok : prefix30.flatten=catalog.take 31 := by decide +kernel
def prefix31 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3]
theorem prefix31_ok : prefix31.flatten=catalog.take 32 := by decide +kernel
def prefix32 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 1)]
theorem prefix32_ok : prefix32.flatten=catalog.take 33 := by decide +kernel
def prefix33 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 2)]
theorem prefix33_ok : prefix33.flatten=catalog.take 34 := by decide +kernel
def prefix34 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 3)]
theorem prefix34_ok : prefix34.flatten=catalog.take 35 := by decide +kernel
def prefix35 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 4)]
theorem prefix35_ok : prefix35.flatten=catalog.take 36 := by decide +kernel
def prefix36 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 5)]
theorem prefix36_ok : prefix36.flatten=catalog.take 37 := by decide +kernel
def prefix37 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 6)]
theorem prefix37_ok : prefix37.flatten=catalog.take 38 := by decide +kernel
def prefix38 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,(block4.take 7)]
theorem prefix38_ok : prefix38.flatten=catalog.take 39 := by decide +kernel
def prefix39 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4]
theorem prefix39_ok : prefix39.flatten=catalog.take 40 := by decide +kernel
def prefix40 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 1)]
theorem prefix40_ok : prefix40.flatten=catalog.take 41 := by decide +kernel
def prefix41 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 2)]
theorem prefix41_ok : prefix41.flatten=catalog.take 42 := by decide +kernel
def prefix42 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 3)]
theorem prefix42_ok : prefix42.flatten=catalog.take 43 := by decide +kernel
def prefix43 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 4)]
theorem prefix43_ok : prefix43.flatten=catalog.take 44 := by decide +kernel
def prefix44 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 5)]
theorem prefix44_ok : prefix44.flatten=catalog.take 45 := by decide +kernel
def prefix45 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 6)]
theorem prefix45_ok : prefix45.flatten=catalog.take 46 := by decide +kernel
def prefix46 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,(block5.take 7)]
theorem prefix46_ok : prefix46.flatten=catalog.take 47 := by decide +kernel
def prefix47 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5]
theorem prefix47_ok : prefix47.flatten=catalog.take 48 := by decide +kernel
def prefix48 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 1)]
theorem prefix48_ok : prefix48.flatten=catalog.take 49 := by decide +kernel
def prefix49 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 2)]
theorem prefix49_ok : prefix49.flatten=catalog.take 50 := by decide +kernel
def prefix50 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 3)]
theorem prefix50_ok : prefix50.flatten=catalog.take 51 := by decide +kernel
def prefix51 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 4)]
theorem prefix51_ok : prefix51.flatten=catalog.take 52 := by decide +kernel
def prefix52 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 5)]
theorem prefix52_ok : prefix52.flatten=catalog.take 53 := by decide +kernel
def prefix53 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 6)]
theorem prefix53_ok : prefix53.flatten=catalog.take 54 := by decide +kernel
def prefix54 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,(block6.take 7)]
theorem prefix54_ok : prefix54.flatten=catalog.take 55 := by decide +kernel
def prefix55 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6]
theorem prefix55_ok : prefix55.flatten=catalog.take 56 := by decide +kernel
def prefix56 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 1)]
theorem prefix56_ok : prefix56.flatten=catalog.take 57 := by decide +kernel
def prefix57 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 2)]
theorem prefix57_ok : prefix57.flatten=catalog.take 58 := by decide +kernel
def prefix58 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 3)]
theorem prefix58_ok : prefix58.flatten=catalog.take 59 := by decide +kernel
def prefix59 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 4)]
theorem prefix59_ok : prefix59.flatten=catalog.take 60 := by decide +kernel
def prefix60 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 5)]
theorem prefix60_ok : prefix60.flatten=catalog.take 61 := by decide +kernel
def prefix61 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 6)]
theorem prefix61_ok : prefix61.flatten=catalog.take 62 := by decide +kernel
def prefix62 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,(block7.take 7)]
theorem prefix62_ok : prefix62.flatten=catalog.take 63 := by decide +kernel
def prefix63 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7]
theorem prefix63_ok : prefix63.flatten=catalog.take 64 := by decide +kernel
def prefix64 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 1)]
theorem prefix64_ok : prefix64.flatten=catalog.take 65 := by decide +kernel
def prefix65 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 2)]
theorem prefix65_ok : prefix65.flatten=catalog.take 66 := by decide +kernel
def prefix66 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 3)]
theorem prefix66_ok : prefix66.flatten=catalog.take 67 := by decide +kernel
def prefix67 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 4)]
theorem prefix67_ok : prefix67.flatten=catalog.take 68 := by decide +kernel
def prefix68 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 5)]
theorem prefix68_ok : prefix68.flatten=catalog.take 69 := by decide +kernel
def prefix69 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 6)]
theorem prefix69_ok : prefix69.flatten=catalog.take 70 := by decide +kernel
def prefix70 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,(block8.take 7)]
theorem prefix70_ok : prefix70.flatten=catalog.take 71 := by decide +kernel
def prefix71 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8]
theorem prefix71_ok : prefix71.flatten=catalog.take 72 := by decide +kernel
def prefix72 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 1)]
theorem prefix72_ok : prefix72.flatten=catalog.take 73 := by decide +kernel
def prefix73 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 2)]
theorem prefix73_ok : prefix73.flatten=catalog.take 74 := by decide +kernel
def prefix74 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 3)]
theorem prefix74_ok : prefix74.flatten=catalog.take 75 := by decide +kernel
def prefix75 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 4)]
theorem prefix75_ok : prefix75.flatten=catalog.take 76 := by decide +kernel
def prefix76 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 5)]
theorem prefix76_ok : prefix76.flatten=catalog.take 77 := by decide +kernel
def prefix77 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 6)]
theorem prefix77_ok : prefix77.flatten=catalog.take 78 := by decide +kernel
def prefix78 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,(block9.take 7)]
theorem prefix78_ok : prefix78.flatten=catalog.take 79 := by decide +kernel
def prefix79 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9]
theorem prefix79_ok : prefix79.flatten=catalog.take 80 := by decide +kernel
def prefix80 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 1)]
theorem prefix80_ok : prefix80.flatten=catalog.take 81 := by decide +kernel
def prefix81 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 2)]
theorem prefix81_ok : prefix81.flatten=catalog.take 82 := by decide +kernel
def prefix82 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 3)]
theorem prefix82_ok : prefix82.flatten=catalog.take 83 := by decide +kernel
def prefix83 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 4)]
theorem prefix83_ok : prefix83.flatten=catalog.take 84 := by decide +kernel
def prefix84 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 5)]
theorem prefix84_ok : prefix84.flatten=catalog.take 85 := by decide +kernel
def prefix85 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 6)]
theorem prefix85_ok : prefix85.flatten=catalog.take 86 := by decide +kernel
def prefix86 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,(block10.take 7)]
theorem prefix86_ok : prefix86.flatten=catalog.take 87 := by decide +kernel
def prefix87 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10]
theorem prefix87_ok : prefix87.flatten=catalog.take 88 := by decide +kernel
def prefix88 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 1)]
theorem prefix88_ok : prefix88.flatten=catalog.take 89 := by decide +kernel
def prefix89 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 2)]
theorem prefix89_ok : prefix89.flatten=catalog.take 90 := by decide +kernel
def prefix90 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 3)]
theorem prefix90_ok : prefix90.flatten=catalog.take 91 := by decide +kernel
def prefix91 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 4)]
theorem prefix91_ok : prefix91.flatten=catalog.take 92 := by decide +kernel
def prefix92 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 5)]
theorem prefix92_ok : prefix92.flatten=catalog.take 93 := by decide +kernel
def prefix93 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 6)]
theorem prefix93_ok : prefix93.flatten=catalog.take 94 := by decide +kernel
def prefix94 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,(block11.take 7)]
theorem prefix94_ok : prefix94.flatten=catalog.take 95 := by decide +kernel
def prefix95 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11]
theorem prefix95_ok : prefix95.flatten=catalog.take 96 := by decide +kernel
def prefix96 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 1)]
theorem prefix96_ok : prefix96.flatten=catalog.take 97 := by decide +kernel
def prefix97 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 2)]
theorem prefix97_ok : prefix97.flatten=catalog.take 98 := by decide +kernel
def prefix98 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 3)]
theorem prefix98_ok : prefix98.flatten=catalog.take 99 := by decide +kernel
def prefix99 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 4)]
theorem prefix99_ok : prefix99.flatten=catalog.take 100 := by decide +kernel
def prefix100 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 5)]
theorem prefix100_ok : prefix100.flatten=catalog.take 101 := by decide +kernel
def prefix101 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 6)]
theorem prefix101_ok : prefix101.flatten=catalog.take 102 := by decide +kernel
def prefix102 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,(block12.take 7)]
theorem prefix102_ok : prefix102.flatten=catalog.take 103 := by decide +kernel
def prefix103 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12]
theorem prefix103_ok : prefix103.flatten=catalog.take 104 := by decide +kernel
def prefix104 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 1)]
theorem prefix104_ok : prefix104.flatten=catalog.take 105 := by decide +kernel
def prefix105 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 2)]
theorem prefix105_ok : prefix105.flatten=catalog.take 106 := by decide +kernel
def prefix106 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 3)]
theorem prefix106_ok : prefix106.flatten=catalog.take 107 := by decide +kernel
def prefix107 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 4)]
theorem prefix107_ok : prefix107.flatten=catalog.take 108 := by decide +kernel
def prefix108 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 5)]
theorem prefix108_ok : prefix108.flatten=catalog.take 109 := by decide +kernel
def prefix109 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 6)]
theorem prefix109_ok : prefix109.flatten=catalog.take 110 := by decide +kernel
def prefix110 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,(block13.take 7)]
theorem prefix110_ok : prefix110.flatten=catalog.take 111 := by decide +kernel
def prefix111 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13]
theorem prefix111_ok : prefix111.flatten=catalog.take 112 := by decide +kernel
def prefix112 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 1)]
theorem prefix112_ok : prefix112.flatten=catalog.take 113 := by decide +kernel
def prefix113 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 2)]
theorem prefix113_ok : prefix113.flatten=catalog.take 114 := by decide +kernel
def prefix114 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 3)]
theorem prefix114_ok : prefix114.flatten=catalog.take 115 := by decide +kernel
def prefix115 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 4)]
theorem prefix115_ok : prefix115.flatten=catalog.take 116 := by decide +kernel
def prefix116 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 5)]
theorem prefix116_ok : prefix116.flatten=catalog.take 117 := by decide +kernel
def prefix117 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 6)]
theorem prefix117_ok : prefix117.flatten=catalog.take 118 := by decide +kernel
def prefix118 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,(block14.take 7)]
theorem prefix118_ok : prefix118.flatten=catalog.take 119 := by decide +kernel
def prefix119 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14]
theorem prefix119_ok : prefix119.flatten=catalog.take 120 := by decide +kernel
def prefix120 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 1)]
theorem prefix120_ok : prefix120.flatten=catalog.take 121 := by decide +kernel
def prefix121 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 2)]
theorem prefix121_ok : prefix121.flatten=catalog.take 122 := by decide +kernel
def prefix122 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 3)]
theorem prefix122_ok : prefix122.flatten=catalog.take 123 := by decide +kernel
def prefix123 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 4)]
theorem prefix123_ok : prefix123.flatten=catalog.take 124 := by decide +kernel
def prefix124 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 5)]
theorem prefix124_ok : prefix124.flatten=catalog.take 125 := by decide +kernel
def prefix125 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 6)]
theorem prefix125_ok : prefix125.flatten=catalog.take 126 := by decide +kernel
def prefix126 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,(block15.take 7)]
theorem prefix126_ok : prefix126.flatten=catalog.take 127 := by decide +kernel
def prefix127 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15]
theorem prefix127_ok : prefix127.flatten=catalog.take 128 := by decide +kernel
def prefix128 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 1)]
theorem prefix128_ok : prefix128.flatten=catalog.take 129 := by decide +kernel
def prefix129 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 2)]
theorem prefix129_ok : prefix129.flatten=catalog.take 130 := by decide +kernel
def prefix130 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 3)]
theorem prefix130_ok : prefix130.flatten=catalog.take 131 := by decide +kernel
def prefix131 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 4)]
theorem prefix131_ok : prefix131.flatten=catalog.take 132 := by decide +kernel
def prefix132 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 5)]
theorem prefix132_ok : prefix132.flatten=catalog.take 133 := by decide +kernel
def prefix133 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 6)]
theorem prefix133_ok : prefix133.flatten=catalog.take 134 := by decide +kernel
def prefix134 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,(block16.take 7)]
theorem prefix134_ok : prefix134.flatten=catalog.take 135 := by decide +kernel
def prefix135 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16]
theorem prefix135_ok : prefix135.flatten=catalog.take 136 := by decide +kernel
def prefix136 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 1)]
theorem prefix136_ok : prefix136.flatten=catalog.take 137 := by decide +kernel
def prefix137 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 2)]
theorem prefix137_ok : prefix137.flatten=catalog.take 138 := by decide +kernel
def prefix138 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 3)]
theorem prefix138_ok : prefix138.flatten=catalog.take 139 := by decide +kernel
def prefix139 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 4)]
theorem prefix139_ok : prefix139.flatten=catalog.take 140 := by decide +kernel
def prefix140 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 5)]
theorem prefix140_ok : prefix140.flatten=catalog.take 141 := by decide +kernel
def prefix141 : List (List (List ℕ×ℕ)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,(block17.take 6)]
theorem prefix141_ok : prefix141.flatten=catalog.take 142 := by decide +kernel
def rn0 : RNode := ⟨8,⟨1,([0,0,0,0,0,0,0,0,1,1,1,1],[7]),[]⟩⟩
def rn1 : RNode := ⟨5,⟨1,([0,0,0,0,0,0,0,1,1,1,1,1],[6]),[]⟩⟩
def rn2 : RNode := ⟨6,⟨1,([0,0,0,0,0,0,0,1,1,1,1,1],[7]),[]⟩⟩
def rn3 : RNode := ⟨0,⟨1,([0,0,0,0,0,0,1,1,1,1,1,1],[5]),[([0,0,0,0,0,1,9,10,10,10,10,10],[5,5])]⟩⟩
def rn4 : RNode := ⟨1,⟨1,([0,0,0,0,0,0,1,1,1,1,1,1],[6]),[([0,0,0,0,0,1,9,10,10,10,10,10],[5,6]),([0,0,0,0,0,1,9,10,10,10,10,10],[6,6])]⟩⟩
def rn5 : RNode := ⟨2,⟨1,([0,0,0,0,0,0,1,1,1,1,1,1],[7]),[([0,0,0,0,0,1,9,10,10,10,10,10],[5,7]),([0,0,0,0,0,1,9,10,10,10,10,10],[6,7]),([0,0,0,0,0,1,9,10,10,10,10,10],[7,7])]⟩⟩
def rn6 : RNode := ⟨41,⟨1,([0,0,0,0,0,0,1,1,1,1,2,2],[5]),[]⟩⟩
def rn7 : RNode := ⟨40,⟨1,([0,0,0,0,0,0,1,1,1,2,2,2],[5]),[]⟩⟩
def rn8 : RNode := ⟨39,⟨1,([0,0,0,0,0,0,1,1,2,2,2,2],[5]),[]⟩⟩
def rn9 : RNode := ⟨37,⟨1,([0,0,0,0,0,0,1,2,2,2,2,2],[5]),[]⟩⟩
def rn10 : RNode := ⟨38,⟨1,([0,0,0,0,0,0,1,2,2,2,2,2],[6]),[]⟩⟩
def rn11 : RNode := ⟨3,⟨1,([0,0,0,0,0,1,1,1,1,1,1,1],[6]),[]⟩⟩
def rn12 : RNode := ⟨4,⟨1,([0,0,0,0,0,1,1,1,1,1,1,1],[7]),[]⟩⟩
def rn13 : RNode := ⟨35,⟨1,([0,0,0,0,0,1,1,1,1,1,2,2],[5]),[]⟩⟩
def rn14 : RNode := ⟨36,⟨1,([0,0,0,0,0,1,1,1,1,1,2,2],[6]),[]⟩⟩
def rn15 : RNode := ⟨34,⟨1,([0,0,0,0,0,1,1,1,1,2,2,2],[5]),[]⟩⟩
def rn16 : RNode := ⟨33,⟨1,([0,0,0,0,0,1,1,1,2,2,2,2],[5]),[]⟩⟩
def rn17 : RNode := ⟨31,⟨1,([0,0,0,0,0,1,1,2,2,2,2,2],[5]),[]⟩⟩
def rn18 : RNode := ⟨32,⟨1,([0,0,0,0,0,1,1,2,2,2,2,2],[6]),[]⟩⟩
def rn19 : RNode := ⟨29,⟨1,([0,0,0,0,0,1,2,2,2,2,2,2],[5]),[]⟩⟩
def rn20 : RNode := ⟨30,⟨1,([0,0,0,0,0,1,2,2,2,2,2,2],[6]),[]⟩⟩
def rn21 : RNode := ⟨64,⟨1,([0,0,0,0,0,1,2,3,3,3,3,3],[5]),[]⟩⟩
def rn22 : RNode := ⟨7,⟨1,([0,0,0,0,1,1,1,1,1,1,1,1],[7]),[]⟩⟩
def rn23 : RNode := ⟨27,⟨1,([0,0,0,0,1,1,1,1,1,1,2,2],[5]),[]⟩⟩
def rn24 : RNode := ⟨28,⟨1,([0,0,0,0,1,1,1,1,1,1,2,2],[6]),[]⟩⟩
def rn25 : RNode := ⟨25,⟨1,([0,0,0,0,1,1,1,1,1,2,2,2],[5]),[]⟩⟩
def rn26 : RNode := ⟨26,⟨1,([0,0,0,0,1,1,1,1,1,2,2,2],[6]),[]⟩⟩
def rn27 : RNode := ⟨9,⟨1,([0,0,0,0,1,1,1,1,2,2,2,2],[4]),[]⟩⟩
def rn28 : RNode := ⟨10,⟨1,([0,0,0,0,1,1,1,1,2,2,2,2],[5]),[]⟩⟩
def rn29 : RNode := ⟨11,⟨1,([0,0,0,0,1,1,1,1,2,2,2,2],[7]),[]⟩⟩
def rn30 : RNode := ⟨63,⟨1,([0,0,0,0,1,1,1,1,2,2,3,3],[5]),[]⟩⟩
def rn31 : RNode := ⟨24,⟨1,([0,0,0,0,1,1,1,2,2,2,2,2],[5]),[]⟩⟩
def rn32 : RNode := ⟨72,⟨1,([0,0,0,0,1,1,1,2,2,2,3,3],[6]),[]⟩⟩
def rn33 : RNode := ⟨71,⟨1,([0,0,0,0,1,1,1,2,2,3,3,3],[6]),[]⟩⟩
def rn34 : RNode := ⟨23,⟨1,([0,0,0,0,1,1,2,2,2,2,2,2],[5]),[]⟩⟩
def rn35 : RNode := ⟨62,⟨1,([0,0,0,0,1,1,2,2,2,2,3,3],[5]),[]⟩⟩
def rn36 : RNode := ⟨70,⟨1,([0,0,0,0,1,1,2,2,2,3,3,3],[6]),[]⟩⟩
def rn37 : RNode := ⟨61,⟨1,([0,0,0,0,1,1,2,2,3,3,3,3],[5]),[]⟩⟩
def rn38 : RNode := ⟨109,⟨1,([0,0,0,0,1,1,2,2,3,3,4,4],[5]),[]⟩⟩
def rn39 : RNode := ⟨43,⟨1,([0,0,0,1,1,1,1,1,1,1,2,2],[6]),[]⟩⟩
def rn40 : RNode := ⟨21,⟨1,([0,0,0,1,1,1,1,1,1,2,2,2],[5]),[]⟩⟩
def rn41 : RNode := ⟨22,⟨1,([0,0,0,1,1,1,1,1,1,2,2,2],[6]),[]⟩⟩
def rn42 : RNode := ⟨19,⟨1,([0,0,0,1,1,1,1,1,2,2,2,2],[5]),[]⟩⟩
def rn43 : RNode := ⟨20,⟨1,([0,0,0,1,1,1,1,1,2,2,2,2],[6]),[]⟩⟩
def rn44 : RNode := ⟨18,⟨1,([0,0,0,1,1,1,1,2,2,2,2,2],[5]),[]⟩⟩
def rn45 : RNode := ⟨57,⟨1,([0,0,0,1,1,1,1,2,2,2,3,3],[5]),[]⟩⟩
def rn46 : RNode := ⟨58,⟨1,([0,0,0,1,1,1,1,2,2,2,3,3],[6]),[]⟩⟩
def rn47 : RNode := ⟨56,⟨1,([0,0,0,1,1,1,1,2,2,2,3,3],[4]),[]⟩⟩
def rn48 : RNode := ⟨69,⟨1,([0,0,0,1,1,1,1,2,2,3,3,3],[6]),[]⟩⟩
def rn49 : RNode := ⟨17,⟨1,([0,0,0,1,1,1,2,2,2,2,2,2],[5]),[]⟩⟩
def rn50 : RNode := ⟨55,⟨1,([0,0,0,1,1,1,2,2,2,2,3,3],[6]),[]⟩⟩
def rn51 : RNode := ⟨54,⟨1,([0,0,0,1,1,1,2,2,2,2,3,3],[4]),[]⟩⟩
def rn52 : RNode := ⟨44,⟨1,([0,0,0,1,1,1,2,2,2,3,3,3],[3]),[]⟩⟩
def rn53 : RNode := ⟨45,⟨1,([0,0,0,1,1,1,2,2,2,3,3,3],[5]),[]⟩⟩
def rn54 : RNode := ⟨46,⟨1,([0,0,0,1,1,1,2,2,2,3,3,3],[6]),[]⟩⟩
def rn55 : RNode := ⟨108,⟨1,([0,0,0,1,1,1,2,2,2,3,4,4],[5]),[]⟩⟩
def rn56 : RNode := ⟨68,⟨1,([0,0,0,1,1,1,2,2,3,3,3,3],[6]),[]⟩⟩
def rn57 : RNode := ⟨91,⟨1,([0,0,0,1,1,1,2,2,3,3,4,4],[4]),[]⟩⟩
def rn58 : RNode := ⟨92,⟨1,([0,0,0,1,1,1,2,2,3,3,4,4],[5]),[]⟩⟩
def rn59 : RNode := ⟨107,⟨1,([0,0,0,1,1,1,2,2,3,4,4,4],[5]),[]⟩⟩
def rn60 : RNode := ⟨106,⟨1,([0,0,0,1,1,1,2,3,3,3,4,4],[5]),[]⟩⟩
def rn61 : RNode := ⟨105,⟨1,([0,0,0,1,1,1,2,3,3,4,4,4],[5]),[]⟩⟩
def rn62 : RNode := ⟨67,⟨1,([0,0,0,1,1,2,2,2,2,3,3,3],[6]),[]⟩⟩
def rn63 : RNode := ⟨66,⟨1,([0,0,0,1,1,2,2,2,3,3,3,3],[6]),[]⟩⟩
def rn64 : RNode := ⟨89,⟨1,([0,0,0,1,1,2,2,2,3,3,4,4],[4]),[]⟩⟩
def rn65 : RNode := ⟨90,⟨1,([0,0,0,1,1,2,2,2,3,3,4,4],[5]),[]⟩⟩
def rn66 : RNode := ⟨104,⟨1,([0,0,0,1,1,2,2,2,3,4,4,4],[5]),[]⟩⟩
def rn67 : RNode := ⟨87,⟨1,([0,0,0,1,1,2,2,3,3,3,4,4],[4]),[]⟩⟩
def rn68 : RNode := ⟨88,⟨1,([0,0,0,1,1,2,2,3,3,3,4,4],[5]),[]⟩⟩
def rn69 : RNode := ⟨85,⟨1,([0,0,0,1,1,2,2,3,3,4,4,4],[4]),[]⟩⟩
def rn70 : RNode := ⟨86,⟨1,([0,0,0,1,1,2,2,3,3,4,4,4],[5]),[]⟩⟩
def rn71 : RNode := ⟨131,⟨1,([0,0,0,1,1,2,2,3,3,4,5,5],[4]),[]⟩⟩
def rn72 : RNode := ⟨130,⟨1,([0,0,0,1,1,2,2,3,4,4,5,5],[4]),[]⟩⟩
def rn73 : RNode := ⟨103,⟨1,([0,0,0,1,1,2,3,3,3,4,4,4],[5]),[]⟩⟩
def rn74 : RNode := ⟨129,⟨1,([0,0,0,1,1,2,3,3,4,4,5,5],[4]),[]⟩⟩
def rn75 : RNode := ⟨102,⟨1,([0,0,0,1,2,2,2,3,3,3,4,4],[5]),[]⟩⟩
def rn76 : RNode := ⟨101,⟨1,([0,0,0,1,2,2,2,3,3,4,4,4],[5]),[]⟩⟩
def rn77 : RNode := ⟨100,⟨1,([0,0,0,1,2,2,3,3,3,4,4,4],[5]),[]⟩⟩
def rn78 : RNode := ⟨128,⟨1,([0,0,0,1,2,2,3,3,4,4,5,5],[4]),[]⟩⟩
def rn79 : RNode := ⟨42,⟨1,([0,0,1,1,1,1,1,1,1,2,2,2],[6]),[]⟩⟩
def rn80 : RNode := ⟨15,⟨1,([0,0,1,1,1,1,1,1,2,2,2,2],[5]),[]⟩⟩
def rn81 : RNode := ⟨16,⟨1,([0,0,1,1,1,1,1,1,2,2,2,2],[6]),[]⟩⟩
def rn82 : RNode := ⟨13,⟨1,([0,0,1,1,1,1,1,2,2,2,2,2],[5]),[]⟩⟩
def rn83 : RNode := ⟨14,⟨1,([0,0,1,1,1,1,1,2,2,2,2,2],[6]),[]⟩⟩
def rn84 : RNode := ⟨12,⟨1,([0,0,1,1,1,1,2,2,2,2,2,2],[5]),[]⟩⟩
def rn85 : RNode := ⟨53,⟨1,([0,0,1,1,1,1,2,2,2,2,3,3],[5]),[]⟩⟩
def rn86 : RNode := ⟨52,⟨1,([0,0,1,1,1,1,2,2,2,2,3,3],[4]),[]⟩⟩
def rn87 : RNode := ⟨51,⟨1,([0,0,1,1,1,1,2,2,2,3,3,3],[6]),[]⟩⟩
def rn88 : RNode := ⟨50,⟨1,([0,0,1,1,1,1,2,2,2,3,3,3],[4]),[]⟩⟩
def rn89 : RNode := ⟨60,⟨1,([0,0,1,1,1,1,2,2,3,3,3,3],[5]),[]⟩⟩
def rn90 : RNode := ⟨99,⟨1,([0,0,1,1,1,1,2,2,3,3,4,4],[5]),[]⟩⟩
def rn91 : RNode := ⟨48,⟨1,([0,0,1,1,1,2,2,2,2,3,3,3],[5]),[]⟩⟩
def rn92 : RNode := ⟨49,⟨1,([0,0,1,1,1,2,2,2,2,3,3,3],[6]),[]⟩⟩
def rn93 : RNode := ⟨47,⟨1,([0,0,1,1,1,2,2,2,2,3,3,3],[4]),[]⟩⟩
def rn94 : RNode := ⟨65,⟨1,([0,0,1,1,1,2,2,2,3,3,3,3],[6]),[]⟩⟩
def rn95 : RNode := ⟨83,⟨1,([0,0,1,1,1,2,2,2,3,3,4,4],[4]),[]⟩⟩
def rn96 : RNode := ⟨84,⟨1,([0,0,1,1,1,2,2,2,3,3,4,4],[5]),[]⟩⟩
def rn97 : RNode := ⟨98,⟨1,([0,0,1,1,1,2,2,2,3,4,4,4],[5]),[]⟩⟩
def rn98 : RNode := ⟨81,⟨1,([0,0,1,1,1,2,2,3,3,3,4,4],[4]),[]⟩⟩
def rn99 : RNode := ⟨82,⟨1,([0,0,1,1,1,2,2,3,3,3,4,4],[5]),[]⟩⟩
def rn100 : RNode := ⟨79,⟨1,([0,0,1,1,1,2,2,3,3,4,4,4],[4]),[]⟩⟩
def rn101 : RNode := ⟨80,⟨1,([0,0,1,1,1,2,2,3,3,4,4,4],[5]),[]⟩⟩
def rn102 : RNode := ⟨127,⟨1,([0,0,1,1,1,2,2,3,3,4,5,5],[4]),[]⟩⟩
def rn103 : RNode := ⟨126,⟨1,([0,0,1,1,1,2,2,3,4,4,5,5],[4]),[]⟩⟩
def rn104 : RNode := ⟨97,⟨1,([0,0,1,1,1,2,3,3,3,4,4,4],[5]),[]⟩⟩
def rn105 : RNode := ⟨125,⟨1,([0,0,1,1,1,2,3,3,4,4,5,5],[4]),[]⟩⟩
def rn106 : RNode := ⟨59,⟨1,([0,0,1,1,2,2,2,2,3,3,3,3],[5]),[]⟩⟩
def rn107 : RNode := ⟨96,⟨1,([0,0,1,1,2,2,2,2,3,3,4,4],[5]),[]⟩⟩
def rn108 : RNode := ⟨77,⟨1,([0,0,1,1,2,2,2,3,3,3,4,4],[4]),[]⟩⟩
def rn109 : RNode := ⟨78,⟨1,([0,0,1,1,2,2,2,3,3,3,4,4],[5]),[]⟩⟩
def rn110 : RNode := ⟨75,⟨1,([0,0,1,1,2,2,2,3,3,4,4,4],[4]),[]⟩⟩
def rn111 : RNode := ⟨76,⟨1,([0,0,1,1,2,2,2,3,3,4,4,4],[5]),[]⟩⟩
def rn112 : RNode := ⟨124,⟨1,([0,0,1,1,2,2,2,3,3,4,5,5],[4]),[]⟩⟩
def rn113 : RNode := ⟨123,⟨1,([0,0,1,1,2,2,2,3,4,4,5,5],[4]),[]⟩⟩
def rn114 : RNode := ⟨95,⟨1,([0,0,1,1,2,2,3,3,3,3,4,4],[5]),[]⟩⟩
def rn115 : RNode := ⟨73,⟨1,([0,0,1,1,2,2,3,3,3,4,4,4],[4]),[]⟩⟩
def rn116 : RNode := ⟨74,⟨1,([0,0,1,1,2,2,3,3,3,4,4,4],[5]),[]⟩⟩
def rn117 : RNode := ⟨122,⟨1,([0,0,1,1,2,2,3,3,3,4,5,5],[4]),[]⟩⟩
def rn118 : RNode := ⟨94,⟨1,([0,0,1,1,2,2,3,3,4,4,4,4],[5]),[]⟩⟩
def rn119 : RNode := ⟨110,⟨1,([0,0,1,1,2,2,3,3,4,4,5,5],[3]),[]⟩⟩
def rn120 : RNode := ⟨111,⟨1,([0,0,1,1,2,2,3,3,4,4,5,5],[4]),[]⟩⟩
def rn121 : RNode := ⟨121,⟨1,([0,0,1,1,2,2,3,3,4,5,5,5],[4]),[]⟩⟩
def rn122 : RNode := ⟨141,⟨1,([0,0,1,1,2,2,3,3,4,5,6,6],[3]),[]⟩⟩
def rn123 : RNode := ⟨120,⟨1,([0,0,1,1,2,2,3,4,4,4,5,5],[4]),[]⟩⟩
def rn124 : RNode := ⟨119,⟨1,([0,0,1,1,2,2,3,4,4,5,5,5],[4]),[]⟩⟩
def rn125 : RNode := ⟨140,⟨1,([0,0,1,1,2,2,3,4,4,5,6,6],[3]),[]⟩⟩
def rn126 : RNode := ⟨139,⟨1,([0,0,1,1,2,2,3,4,5,5,6,6],[3]),[]⟩⟩
def rn127 : RNode := ⟨118,⟨1,([0,0,1,1,2,3,3,3,4,4,5,5],[4]),[]⟩⟩
def rn128 : RNode := ⟨117,⟨1,([0,0,1,1,2,3,3,4,4,4,5,5],[4]),[]⟩⟩
def rn129 : RNode := ⟨116,⟨1,([0,0,1,1,2,3,3,4,4,5,5,5],[4]),[]⟩⟩
def rn130 : RNode := ⟨138,⟨1,([0,0,1,1,2,3,3,4,4,5,6,6],[3]),[]⟩⟩
def rn131 : RNode := ⟨137,⟨1,([0,0,1,1,2,3,3,4,5,5,6,6],[3]),[]⟩⟩
def rn132 : RNode := ⟨136,⟨1,([0,0,1,1,2,3,4,4,5,5,6,6],[3]),[]⟩⟩
def rn133 : RNode := ⟨93,⟨1,([0,0,1,2,2,2,3,3,3,4,4,4],[5]),[]⟩⟩
def rn134 : RNode := ⟨115,⟨1,([0,0,1,2,2,2,3,3,4,4,5,5],[4]),[]⟩⟩
def rn135 : RNode := ⟨114,⟨1,([0,0,1,2,2,3,3,3,4,4,5,5],[4]),[]⟩⟩
def rn136 : RNode := ⟨113,⟨1,([0,0,1,2,2,3,3,4,4,4,5,5],[4]),[]⟩⟩
def rn137 : RNode := ⟨112,⟨1,([0,0,1,2,2,3,3,4,4,5,5,5],[4]),[]⟩⟩
def rn138 : RNode := ⟨135,⟨1,([0,0,1,2,2,3,3,4,4,5,6,6],[3]),[]⟩⟩
def rn139 : RNode := ⟨134,⟨1,([0,0,1,2,2,3,3,4,5,5,6,6],[3]),[]⟩⟩
def rn140 : RNode := ⟨133,⟨1,([0,0,1,2,2,3,4,4,5,5,6,6],[3]),[]⟩⟩
def rn141 : RNode := ⟨132,⟨1,([0,0,1,2,3,3,4,4,5,5,6,6],[3]),[]⟩⟩
def rn142 : RNode := ⟨0,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[5,5]),[]⟩⟩
def rn143 : RNode := ⟨1,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[5,6]),[]⟩⟩
def rn144 : RNode := ⟨2,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[5,7]),[]⟩⟩
def rn145 : RNode := ⟨1,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[6,6]),[]⟩⟩
def rn146 : RNode := ⟨2,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[6,7]),[]⟩⟩
def rn147 : RNode := ⟨2,⟨2,([0,0,0,0,0,1,9,10,10,10,10,10],[7,7]),[]⟩⟩
end Erdos539Twelve
