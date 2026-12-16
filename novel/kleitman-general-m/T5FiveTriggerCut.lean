import Lean

/-!
# A five-trigger cut for the shifted n = 21 relaxation

Ten explicit pairs of triggers would each force a four-matching through
certified one-step shifts. The pair constraints imply the integer clique
cut below, which strengthens the fractional relaxation. This is not an
upper bound for the extremal value e(21, 4).
-/
set_option maxRecDepth 10000
set_option linter.unusedVariables true
namespace KleitmanT5
abbrev Disj (a b : Nat) : Prop := a &&& b = 0
abbrev No4 (F : List Nat) : Prop :=
  ∀ a b c d, a ∈ F → b ∈ F → c ∈ F → d ∈ F →
    Disj a b → Disj a c → Disj a d → Disj b c → Disj b d → Disj c d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False
abbrev Shifted (F : List Nat) : Prop :=
  ∀ m, m ∈ F → ∀ i j, i < j → j < 21 →
    Nat.testBit m j = true → Nat.testBit m i = false →
    (m ^^^ (2 ^ i ^^^ 2 ^ j)) ∈ F
def ind (F : List Nat) (m : Nat) : Int := if m ∈ F then 1 else 0
theorem ind_bounds (F : List Nat) (m : Nat) : 0 ≤ ind F m ∧ ind F m ≤ 1 := by
  simp only [ind]
  split <;> decide
theorem pairBound (F : List Nat) (a b : Nat)
    (h : a ∈ F → b ∈ F → False) : ind F a + ind F b ≤ 1 := by
  by_cases ha : a ∈ F
  · have hb : b ∉ F := h ha
    simp [ind, ha, hb]
  · simpa [ind, ha] using (ind_bounds F b).2
theorem incompatible01 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559234 ∈ F) (hb : 559176 ∈ F) : False := by
  have hw0_0 : 559233 ∈ F :=
    hs 559234 ha 0 1 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559169 ∈ F :=
    hs 559233 hw0_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557377 ∈ F :=
    hs 559169 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 528705 ∈ F :=
    hs 557377 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 69953 ∈ F :=
    hs 528705 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 557698 ∈ F :=
    hs 559234 ha 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 533122 ∈ F :=
    hs 557698 hw1_0 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 139906 ∈ F :=
    hs 533122 hw1_1 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 559172 ∈ F :=
    hs 559176 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 559124 ∈ F :=
    hs 559172 hw2_0 4 6 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 558100 ∈ F :=
    hs 559124 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 541716 ∈ F :=
    hs 558100 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 279572 ∈ F :=
    hs 541716 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 559144 ∈ F :=
    hs 559176 hb 5 6 (by decide) (by decide) (by decide) (by decide)
  exact hn 69953 139906 279572 559144 hw0_4 hw1_2 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible02 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559234 ∈ F) (hb : 558216 ∈ F) : False := by
  have hw0_0 : 559233 ∈ F :=
    hs 559234 ha 0 1 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559233 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 558097 ∈ F :=
    hs 559121 hw0_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 529425 ∈ F :=
    hs 558097 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 70673 ∈ F :=
    hs 529425 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559138 ∈ F :=
    hs 559234 ha 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 534562 ∈ F :=
    hs 559138 hw1_0 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 141346 ∈ F :=
    hs 534562 hw1_1 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 558212 ∈ F :=
    hs 558216 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 558148 ∈ F :=
    hs 558212 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 557380 ∈ F :=
    hs 558148 hw2_1 8 10 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 540996 ∈ F :=
    hs 557380 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 278852 ∈ F :=
    hs 540996 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 557704 ∈ F :=
    hs 558216 hb 9 10 (by decide) (by decide) (by decide) (by decide)
  exact hn 70673 141346 278852 557704 hw0_4 hw1_2 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible03 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559234 ∈ F) (hb : 542856 ∈ F) : False := by
  have hw0_0 : 559233 ∈ F :=
    hs 559234 ha 0 1 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559233 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 559121 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 540945 ∈ F :=
    hs 557329 hw0_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 82193 ∈ F :=
    hs 540945 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559138 ∈ F :=
    hs 559234 ha 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 557602 ∈ F :=
    hs 559138 hw1_0 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 164386 ∈ F :=
    hs 557602 hw1_1 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 542852 ∈ F :=
    hs 542856 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 542788 ∈ F :=
    hs 542852 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 541764 ∈ F :=
    hs 542788 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 529476 ∈ F :=
    hs 541764 hw2_2 12 14 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 267332 ∈ F :=
    hs 529476 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 534664 ∈ F :=
    hs 542856 hb 13 14 (by decide) (by decide) (by decide) (by decide)
  exact hn 82193 164386 267332 534664 hw0_4 hw1_2 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible04 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559234 ∈ F) (hb : 297096 ∈ F) : False := by
  have hw0_0 : 559233 ∈ F :=
    hs 559234 ha 0 1 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559233 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 559121 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 528657 ∈ F :=
    hs 557329 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 266513 ∈ F :=
    hs 528657 hw0_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559138 ∈ F :=
    hs 559234 ha 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 557602 ∈ F :=
    hs 559138 hw1_0 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 533026 ∈ F :=
    hs 557602 hw1_1 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 297092 ∈ F :=
    hs 297096 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 297028 ∈ F :=
    hs 297092 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 296004 ∈ F :=
    hs 297028 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 279620 ∈ F :=
    hs 296004 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 83012 ∈ F :=
    hs 279620 hw2_3 16 18 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 166024 ∈ F :=
    hs 297096 hb 17 18 (by decide) (by decide) (by decide) (by decide)
  exact hn 266513 533026 83012 166024 hw0_4 hw1_2 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible12 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559176 ∈ F) (hb : 558216 ∈ F) : False := by
  have hw0_0 : 559169 ∈ F :=
    hs 559176 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559169 hw0_0 4 6 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 558097 ∈ F :=
    hs 559121 hw0_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 529425 ∈ F :=
    hs 558097 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 70673 ∈ F :=
    hs 529425 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559170 ∈ F :=
    hs 559176 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 559138 ∈ F :=
    hs 559170 hw1_0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 534562 ∈ F :=
    hs 559138 hw1_1 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 141346 ∈ F :=
    hs 534562 hw1_2 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 558212 ∈ F :=
    hs 558216 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 558148 ∈ F :=
    hs 558212 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 557380 ∈ F :=
    hs 558148 hw2_1 8 10 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 540996 ∈ F :=
    hs 557380 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 278852 ∈ F :=
    hs 540996 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 557704 ∈ F :=
    hs 558216 hb 9 10 (by decide) (by decide) (by decide) (by decide)
  exact hn 70673 141346 278852 557704 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible13 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559176 ∈ F) (hb : 542856 ∈ F) : False := by
  have hw0_0 : 559169 ∈ F :=
    hs 559176 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559169 hw0_0 4 6 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 559121 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 540945 ∈ F :=
    hs 557329 hw0_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 82193 ∈ F :=
    hs 540945 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559170 ∈ F :=
    hs 559176 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 559138 ∈ F :=
    hs 559170 hw1_0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 557602 ∈ F :=
    hs 559138 hw1_1 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 164386 ∈ F :=
    hs 557602 hw1_2 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 542852 ∈ F :=
    hs 542856 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 542788 ∈ F :=
    hs 542852 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 541764 ∈ F :=
    hs 542788 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 529476 ∈ F :=
    hs 541764 hw2_2 12 14 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 267332 ∈ F :=
    hs 529476 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 534664 ∈ F :=
    hs 542856 hb 13 14 (by decide) (by decide) (by decide) (by decide)
  exact hn 82193 164386 267332 534664 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible14 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 559176 ∈ F) (hb : 297096 ∈ F) : False := by
  have hw0_0 : 559169 ∈ F :=
    hs 559176 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 559121 ∈ F :=
    hs 559169 hw0_0 4 6 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 559121 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 528657 ∈ F :=
    hs 557329 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 266513 ∈ F :=
    hs 528657 hw0_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 559170 ∈ F :=
    hs 559176 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 559138 ∈ F :=
    hs 559170 hw1_0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 557602 ∈ F :=
    hs 559138 hw1_1 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 533026 ∈ F :=
    hs 557602 hw1_2 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 297092 ∈ F :=
    hs 297096 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 297028 ∈ F :=
    hs 297092 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 296004 ∈ F :=
    hs 297028 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 279620 ∈ F :=
    hs 296004 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 83012 ∈ F :=
    hs 279620 hw2_3 16 18 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 166024 ∈ F :=
    hs 297096 hb 17 18 (by decide) (by decide) (by decide) (by decide)
  exact hn 266513 533026 83012 166024 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible23 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 558216 ∈ F) (hb : 542856 ∈ F) : False := by
  have hw0_0 : 558209 ∈ F :=
    hs 558216 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 558097 ∈ F :=
    hs 558209 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 558097 hw0_1 8 10 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 540945 ∈ F :=
    hs 557329 hw0_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 82193 ∈ F :=
    hs 540945 hw0_3 16 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 558210 ∈ F :=
    hs 558216 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 558114 ∈ F :=
    hs 558210 hw1_0 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 557602 ∈ F :=
    hs 558114 hw1_1 9 10 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 164386 ∈ F :=
    hs 557602 hw1_2 17 19 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 542852 ∈ F :=
    hs 542856 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 542788 ∈ F :=
    hs 542852 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 541764 ∈ F :=
    hs 542788 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 529476 ∈ F :=
    hs 541764 hw2_2 12 14 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 267332 ∈ F :=
    hs 529476 hw2_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 534664 ∈ F :=
    hs 542856 hb 13 14 (by decide) (by decide) (by decide) (by decide)
  exact hn 82193 164386 267332 534664 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible24 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 558216 ∈ F) (hb : 297096 ∈ F) : False := by
  have hw0_0 : 558209 ∈ F :=
    hs 558216 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 558097 ∈ F :=
    hs 558209 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 557329 ∈ F :=
    hs 558097 hw0_1 8 10 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 528657 ∈ F :=
    hs 557329 hw0_2 12 15 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 266513 ∈ F :=
    hs 528657 hw0_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 558210 ∈ F :=
    hs 558216 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 558114 ∈ F :=
    hs 558210 hw1_0 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 557602 ∈ F :=
    hs 558114 hw1_1 9 10 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 533026 ∈ F :=
    hs 557602 hw1_2 13 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 297092 ∈ F :=
    hs 297096 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 297028 ∈ F :=
    hs 297092 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 296004 ∈ F :=
    hs 297028 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 279620 ∈ F :=
    hs 296004 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 83012 ∈ F :=
    hs 279620 hw2_3 16 18 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 166024 ∈ F :=
    hs 297096 hb 17 18 (by decide) (by decide) (by decide) (by decide)
  exact hn 266513 533026 83012 166024 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem incompatible34 {F : List Nat} (hs : Shifted F) (hn : No4 F)
    (ha : 542856 ∈ F) (hb : 297096 ∈ F) : False := by
  have hw0_0 : 542849 ∈ F :=
    hs 542856 ha 0 3 (by decide) (by decide) (by decide) (by decide)
  have hw0_1 : 542737 ∈ F :=
    hs 542849 hw0_0 4 7 (by decide) (by decide) (by decide) (by decide)
  have hw0_2 : 540945 ∈ F :=
    hs 542737 hw0_1 8 11 (by decide) (by decide) (by decide) (by decide)
  have hw0_3 : 528657 ∈ F :=
    hs 540945 hw0_2 12 14 (by decide) (by decide) (by decide) (by decide)
  have hw0_4 : 266513 ∈ F :=
    hs 528657 hw0_3 18 19 (by decide) (by decide) (by decide) (by decide)
  have hw1_0 : 542850 ∈ F :=
    hs 542856 ha 1 3 (by decide) (by decide) (by decide) (by decide)
  have hw1_1 : 542754 ∈ F :=
    hs 542850 hw1_0 5 7 (by decide) (by decide) (by decide) (by decide)
  have hw1_2 : 541218 ∈ F :=
    hs 542754 hw1_1 9 11 (by decide) (by decide) (by decide) (by decide)
  have hw1_3 : 533026 ∈ F :=
    hs 541218 hw1_2 13 14 (by decide) (by decide) (by decide) (by decide)
  have hw2_0 : 297092 ∈ F :=
    hs 297096 hb 2 3 (by decide) (by decide) (by decide) (by decide)
  have hw2_1 : 297028 ∈ F :=
    hs 297092 hw2_0 6 7 (by decide) (by decide) (by decide) (by decide)
  have hw2_2 : 296004 ∈ F :=
    hs 297028 hw2_1 10 11 (by decide) (by decide) (by decide) (by decide)
  have hw2_3 : 279620 ∈ F :=
    hs 296004 hw2_2 14 15 (by decide) (by decide) (by decide) (by decide)
  have hw2_4 : 83012 ∈ F :=
    hs 279620 hw2_3 16 18 (by decide) (by decide) (by decide) (by decide)
  have hw3_0 : 166024 ∈ F :=
    hs 297096 hb 17 18 (by decide) (by decide) (by decide) (by decide)
  exact hn 266513 533026 83012 166024 hw0_4 hw1_3 hw2_4 hw3_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem fiveTriggerCut {F : List Nat} (hs : Shifted F) (hn : No4 F) :
    ind F 559234 + ind F 559176 + ind F 558216 + ind F 542856 + ind F 297096 ≤ 1 := by
  have hi0 := ind_bounds F 559234
  have hi1 := ind_bounds F 559176
  have hi2 := ind_bounds F 558216
  have hi3 := ind_bounds F 542856
  have hi4 := ind_bounds F 297096
  have h01 := pairBound F 559234 559176 (incompatible01 hs hn)
  have h02 := pairBound F 559234 558216 (incompatible02 hs hn)
  have h03 := pairBound F 559234 542856 (incompatible03 hs hn)
  have h04 := pairBound F 559234 297096 (incompatible04 hs hn)
  have h12 := pairBound F 559176 558216 (incompatible12 hs hn)
  have h13 := pairBound F 559176 542856 (incompatible13 hs hn)
  have h14 := pairBound F 559176 297096 (incompatible14 hs hn)
  have h23 := pairBound F 558216 542856 (incompatible23 hs hn)
  have h24 := pairBound F 558216 297096 (incompatible24 hs hn)
  have h34 := pairBound F 542856 297096 (incompatible34 hs hn)
  omega
#print axioms fiveTriggerCut
end KleitmanT5
