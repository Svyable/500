import Block

/-
  Property B for 5-uniform hypergraphs: m(5) ≤ 51.

  The witness is the Abbott–Hanson (1969) construction: the Fano plane on
  vertices 0–6 is the 3-uniform core, U = 7–11, V = 12–16.
  The non-2-colorability is checked by the Lean kernel (`decide +kernel`,
  no compiled evaluation) over all 2^17 colourings, split into 32 blocks.
-/
namespace ProofAtlas500.PropertyB

/-- The 51 edges of the Abbott–Hanson hypergraph. -/
def ah51 : List (List (Fin 17)) := [
    [0, 1, 2, 7, 12],
    [0, 3, 4, 7, 12],
    [0, 5, 6, 7, 12],
    [1, 3, 5, 7, 12],
    [1, 4, 6, 7, 12],
    [2, 3, 6, 7, 12],
    [2, 4, 5, 7, 12],
    [0, 1, 2, 8, 13],
    [0, 3, 4, 8, 13],
    [0, 5, 6, 8, 13],
    [1, 3, 5, 8, 13],
    [1, 4, 6, 8, 13],
    [2, 3, 6, 8, 13],
    [2, 4, 5, 8, 13],
    [0, 1, 2, 9, 14],
    [0, 3, 4, 9, 14],
    [0, 5, 6, 9, 14],
    [1, 3, 5, 9, 14],
    [1, 4, 6, 9, 14],
    [2, 3, 6, 9, 14],
    [2, 4, 5, 9, 14],
    [0, 1, 2, 10, 15],
    [0, 3, 4, 10, 15],
    [0, 5, 6, 10, 15],
    [1, 3, 5, 10, 15],
    [1, 4, 6, 10, 15],
    [2, 3, 6, 10, 15],
    [2, 4, 5, 10, 15],
    [0, 1, 2, 11, 16],
    [0, 3, 4, 11, 16],
    [0, 5, 6, 11, 16],
    [1, 3, 5, 11, 16],
    [1, 4, 6, 11, 16],
    [2, 3, 6, 11, 16],
    [2, 4, 5, 11, 16],
    [7, 8, 9, 10, 11],
    [7, 13, 14, 15, 16],
    [8, 12, 14, 15, 16],
    [9, 12, 13, 15, 16],
    [10, 12, 13, 14, 16],
    [11, 12, 13, 14, 15],
    [9, 10, 11, 12, 13],
    [8, 10, 11, 12, 14],
    [8, 9, 11, 12, 15],
    [8, 9, 10, 12, 16],
    [7, 10, 11, 13, 14],
    [7, 9, 11, 13, 15],
    [7, 9, 10, 13, 16],
    [7, 8, 11, 14, 15],
    [7, 8, 10, 14, 16],
    [7, 8, 9, 15, 16]]

def leaf (c : Nat) : Bool :=
  ah51.any fun e => (c &&& maskOf e == maskOf e) || (c &&& maskOf e == 0)

def go : Nat → Nat → Bool
  | 0, acc => leaf acc
  | k + 1, acc => go k acc && go k (acc + 2 ^ k)
theorem block_0 : go 12 (0 + 0 * 2 ^ 12) = true := by decide +kernel
theorem block_1 : go 12 (0 + 1 * 2 ^ 12) = true := by decide +kernel
theorem block_2 : go 12 (0 + 2 * 2 ^ 12) = true := by decide +kernel
theorem block_3 : go 12 (0 + 3 * 2 ^ 12) = true := by decide +kernel
theorem block_4 : go 12 (0 + 4 * 2 ^ 12) = true := by decide +kernel
theorem block_5 : go 12 (0 + 5 * 2 ^ 12) = true := by decide +kernel
theorem block_6 : go 12 (0 + 6 * 2 ^ 12) = true := by decide +kernel
theorem block_7 : go 12 (0 + 7 * 2 ^ 12) = true := by decide +kernel
theorem block_8 : go 12 (0 + 8 * 2 ^ 12) = true := by decide +kernel
theorem block_9 : go 12 (0 + 9 * 2 ^ 12) = true := by decide +kernel
theorem block_10 : go 12 (0 + 10 * 2 ^ 12) = true := by decide +kernel
theorem block_11 : go 12 (0 + 11 * 2 ^ 12) = true := by decide +kernel
theorem block_12 : go 12 (0 + 12 * 2 ^ 12) = true := by decide +kernel
theorem block_13 : go 12 (0 + 13 * 2 ^ 12) = true := by decide +kernel
theorem block_14 : go 12 (0 + 14 * 2 ^ 12) = true := by decide +kernel
theorem block_15 : go 12 (0 + 15 * 2 ^ 12) = true := by decide +kernel
theorem block_16 : go 12 (0 + 16 * 2 ^ 12) = true := by decide +kernel
theorem block_17 : go 12 (0 + 17 * 2 ^ 12) = true := by decide +kernel
theorem block_18 : go 12 (0 + 18 * 2 ^ 12) = true := by decide +kernel
theorem block_19 : go 12 (0 + 19 * 2 ^ 12) = true := by decide +kernel
theorem block_20 : go 12 (0 + 20 * 2 ^ 12) = true := by decide +kernel
theorem block_21 : go 12 (0 + 21 * 2 ^ 12) = true := by decide +kernel
theorem block_22 : go 12 (0 + 22 * 2 ^ 12) = true := by decide +kernel
theorem block_23 : go 12 (0 + 23 * 2 ^ 12) = true := by decide +kernel
theorem block_24 : go 12 (0 + 24 * 2 ^ 12) = true := by decide +kernel
theorem block_25 : go 12 (0 + 25 * 2 ^ 12) = true := by decide +kernel
theorem block_26 : go 12 (0 + 26 * 2 ^ 12) = true := by decide +kernel
theorem block_27 : go 12 (0 + 27 * 2 ^ 12) = true := by decide +kernel
theorem block_28 : go 12 (0 + 28 * 2 ^ 12) = true := by decide +kernel
theorem block_29 : go 12 (0 + 29 * 2 ^ 12) = true := by decide +kernel
theorem block_30 : go 12 (0 + 30 * 2 ^ 12) = true := by decide +kernel
theorem block_31 : go 12 (0 + 31 * 2 ^ 12) = true := by decide +kernel

theorem go_succ (k acc : Nat) :
    go (k + 1) acc = true ↔ go k acc = true ∧ go k (acc + 2 ^ k) = true := by
  simp [go]

theorem go_sound : ∀ k acc, go k acc = true → ∀ d, d < 2 ^ k → leaf (acc + d) = true
  | 0, acc, h, d, hd => by
      have hd0 : d = 0 := by simp at hd; omega
      subst hd0
      simpa [go] using h
  | k + 1, acc, h, d, hd => by
      rw [go_succ] at h
      by_cases hdk : d < 2 ^ k
      · exact go_sound k acc h.1 d hdk
      · have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2 : d - 2 ^ k < 2 ^ k := by omega
        have := go_sound k (acc + 2 ^ k) h.2 (d - 2 ^ k) h2
        have e : acc + 2 ^ k + (d - 2 ^ k) = acc + d := by omega
        rwa [e] at this

theorem go_of_blocks (k : Nat) : ∀ j acc,
    (∀ a, a < 2 ^ j → go k (acc + a * 2 ^ k) = true) → go (k + j) acc = true
  | 0, acc, h => by simpa using h 0 (by decide)
  | j + 1, acc, h => by
      rw [← Nat.add_assoc, go_succ]
      have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      constructor
      · exact go_of_blocks k j acc fun a ha => h a (by omega)
      · refine go_of_blocks k j (acc + 2 ^ (k + j)) fun a ha => ?_
        have e : acc + 2 ^ (k + j) + a * 2 ^ k = acc + (a + 2 ^ j) * 2 ^ k := by
          rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2 ^ k) (2 ^ j)]; ac_rfl
        rw [e]; exact h _ (by omega)

theorem all_blocks : ∀ a, a < 2 ^ 5 → go 12 (0 + a * 2 ^ 12) = true
  | 0, _ => block_0
  | 1, _ => block_1
  | 2, _ => block_2
  | 3, _ => block_3
  | 4, _ => block_4
  | 5, _ => block_5
  | 6, _ => block_6
  | 7, _ => block_7
  | 8, _ => block_8
  | 9, _ => block_9
  | 10, _ => block_10
  | 11, _ => block_11
  | 12, _ => block_12
  | 13, _ => block_13
  | 14, _ => block_14
  | 15, _ => block_15
  | 16, _ => block_16
  | 17, _ => block_17
  | 18, _ => block_18
  | 19, _ => block_19
  | 20, _ => block_20
  | 21, _ => block_21
  | 22, _ => block_22
  | 23, _ => block_23
  | 24, _ => block_24
  | 25, _ => block_25
  | 26, _ => block_26
  | 27, _ => block_27
  | 28, _ => block_28
  | 29, _ => block_29
  | 30, _ => block_30
  | 31, _ => block_31
  | _ + 32, h => absurd h (by omega)

theorem go17 : go 17 0 = true := go_of_blocks 12 5 0 all_blocks

/-- The Abbott–Hanson hypergraph does not have Property B. -/
theorem ah51_not_twoColorable : ¬ TwoColorable ah51 := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc, hcf⟩ := exists_code 17 f
  have hl := go_sound 17 0 go17 c hc
  rw [Nat.zero_add] at hl
  obtain ⟨e, he, hm⟩ := mono_of_any f c hcf ah51 hl
  exact hf e he hm

/-- **m(5) ≤ 51.** There is a 5-uniform hypergraph with 51 distinct edges
that is not 2-colourable. -/
theorem m5_le_51 : ∃ E : List (List (Fin 17)), E.length = 51 ∧ E.Nodup ∧
    (∀ e ∈ E, e.length = 5 ∧ e.Pairwise (· < ·)) ∧ ¬ TwoColorable E :=
  ⟨ah51, by decide +kernel, by decide +kernel, by decide +kernel, ah51_not_twoColorable⟩

end ProofAtlas500.PropertyB

#print axioms ProofAtlas500.PropertyB.m5_le_51
