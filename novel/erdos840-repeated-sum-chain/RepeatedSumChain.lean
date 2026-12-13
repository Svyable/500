/- SPDX-License-Identifier: Apache-2.0

  Exact finite repeated-sum obstruction related to Erdős 840/864.
  Two distinct sorted representations of a sum are distinguished by
  their smaller entries. The proof uses only Lean core.
-/
namespace RepeatedSumChain

/-- A sum has two different unordered representations, with diagonals allowed. -/
def RepeatedSum (A : Int → Prop) (s : Int) : Prop :=
  ∃ x y u v : Int,
    A x ∧ A y ∧ A u ∧ A v ∧ x ≤ y ∧ u ≤ v ∧ x < u ∧
      x + y = s ∧ u + v = s

/-- At least n different repeated sums, expressed by an actual finite injection. -/
def AtLeastRepeated (A : Int → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → Int, (∀ i j, f i = f j → i = j) ∧
    ∀ i, RepeatedSum A (f i)

/-- Two starts of a common positive shift create a repeated sum. -/
theorem repeated_of_shift (A : Int → Prop) {x y d : Int}
    (hx : A x) (hy : A y) (hxd : A (x + d)) (hyd : A (y + d))
    (hxy : x < y) (hd : 0 < d) : RepeatedSum A (x + y + d) := by
  by_cases h : y ≤ x + d
  · exact ⟨x, y + d, y, x + d, hx, hyd, hy, hxd,
      by omega, h, hxy, by omega, by omega⟩
  · exact ⟨x, y + d, x + d, y, hx, hyd, hxd, hy,
      by omega, by omega, by omega, by omega, by omega⟩

/-- The two boundary chains of strict pairs of k+2 starts.
    Indices 0 through k use the smallest start; the remaining k
    use the largest start. -/
def collisionChain (a : Nat → Int) (d : Int) (k i : Nat) : Int :=
  if i ≤ k then a 0 + a (i + 1) + d
  else a (i - k) + a (k + 1) + d

theorem chain_strict (a : Nat → Int) (d : Int) (k : Nat)
    (hinc : ∀ i j : Nat, i < j → j < k + 2 → a i < a j)
    (i j : Nat) (hij : i < j) (hj : j < 2 * k + 1) :
    collisionChain a d k i < collisionChain a d k j := by
  by_cases hi : i ≤ k
  · by_cases hjk : j ≤ k
    · have h := hinc (i + 1) (j + 1) (by omega) (by omega)
      simp only [collisionChain, ite_eq_left hi, ite_eq_left hjk]
      omega
    · have hl : a (i + 1) ≤ a (k + 1) := by
        by_cases he : i + 1 = k + 1
        · rw [he] <;> omega
        · have h := hinc (i + 1) (k + 1) (by omega) (by omega)
          omega
      have hr := hinc 0 (j - k) (by omega) (by omega)
      simp only [collisionChain, ite_eq_left hi, ite_eq_right hjk]
      omega
  · have hjk : ¬ j ≤ k := by omega
    have h := hinc (i - k) (j - k) (by omega) (by omega)
    simp only [collisionChain, ite_eq_right hi, ite_eq_right hjk]
    omega

theorem chain_repeated (A : Int → Prop) (a : Nat → Int) (d : Int) (k : Nat)
    (hd : 0 < d)
    (hinc : ∀ i j : Nat, i < j → j < k + 2 → a i < a j)
    (hmem : ∀ i : Nat, i < k + 2 → A (a i) ∧ A (a i + d))
    (i : Nat) (hi : i < 2 * k + 1) :
    RepeatedSum A (collisionChain a d k i) := by
  by_cases h : i ≤ k
  · have h0 := hmem 0 (by omega)
    have h1 := hmem (i + 1) (by omega)
    have hl := hinc 0 (i + 1) (by omega) (by omega)
    simp only [collisionChain, ite_eq_left h]
    exact repeated_of_shift A h0.1 h1.1 h0.2 h1.2 hl hd
  · have h0 := hmem (i - k) (by omega)
    have h1 := hmem (k + 1) (by omega)
    have hl := hinc (i - k) (k + 1) (by omega) (by omega)
    simp only [collisionChain, ite_eq_right h]
    exact repeated_of_shift A h0.1 h1.1 h0.2 h1.2 hl hd

theorem repeated_sums_of_chain (A : Int → Prop) (a : Nat → Int)
    (d : Int) (k : Nat) (hd : 0 < d)
    (hinc : ∀ i j : Nat, i < j → j < k + 2 → a i < a j)
    (hmem : ∀ i : Nat, i < k + 2 → A (a i) ∧ A (a i + d)) :
    AtLeastRepeated A (2 * k + 1) := by
  refine ⟨fun i => collisionChain a d k i.val, ?_, ?_⟩
  · intro i j he
    apply Fin.ext
    change collisionChain a d k i.val = collisionChain a d k j.val at he
    by_cases hlt : i.val < j.val
    · have h := chain_strict a d k hinc i.val j.val hlt j.isLt
      omega
    · by_cases hgt : j.val < i.val
      · have h := chain_strict a d k hinc j.val i.val hgt i.isLt
        omega
      · omega
  · intro i
    exact chain_repeated A a d k hd hinc hmem i.val i.isLt

/-- Main variant: r ordered starts force at least 2r-3 different repeated
    sums. No finiteness of A itself or Sidon hypothesis is needed. -/
theorem popular_shift_repeated_sums (A : Int → Prop) (a : Nat → Int)
    (r : Nat) (hr : 2 ≤ r) (d : Int) (hd : 0 < d)
    (hinc : ∀ i j : Nat, i < j → j < r → a i < a j)
    (hmem : ∀ i : Nat, i < r → A (a i) ∧ A (a i + d)) :
    AtLeastRepeated A (2 * r - 3) := by
  have h := repeated_sums_of_chain A a d (r - 2) hd
    (fun i j hij hj => hinc i j hij (by omega))
    (fun i hi => hmem i (by omega))
  have hn : 2 * (r - 2) + 1 = 2 * r - 3 := by omega
  rw [hn] at h
  exact h

/-- Sharpness: the interval [0,m] has precisely the repeated sums
    2 through 2m-2, inclusive. -/
theorem interval_repeated_sum_iff (m s : Int) (_hm : 2 ≤ m) :
    RepeatedSum (fun x => 0 ≤ x ∧ x ≤ m) s ↔
      2 ≤ s ∧ s ≤ 2 * m - 2 := by
  constructor
  · intro h
    obtain ⟨x, y, u, v, hx, hy, hu, hv, hxy, huv, hxu, hs, ht⟩ := h
    change 0 ≤ x ∧ x ≤ m at hx
    change 0 ≤ y ∧ y ≤ m at hy
    change 0 ≤ u ∧ u ≤ m at hu
    change 0 ≤ v ∧ v ≤ m at hv
    omega
  · intro hs
    let u : Int := s / 2
    let v : Int := s - u
    refine ⟨u - 1, v + 1, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [u, v] <;> omega

/-- In that sharp example the shift 1 has exactly the starts 0,...,m-1. -/
theorem interval_shift_start_iff (m x : Int) :
    ((0 ≤ x ∧ x ≤ m) ∧ (0 ≤ x + 1 ∧ x + 1 ≤ m)) ↔
      0 ≤ x ∧ x < m := by
  omega

/-- Zero shift is excluded: the two-point interval has no repeated sum. -/
theorem two_point_no_repeat (s : Int) :
    ¬ RepeatedSum (fun x => 0 ≤ x ∧ x ≤ 1) s := by
  intro h
  obtain ⟨x, y, u, v, hx, hy, hu, hv, hxy, huv, hxu, hs, ht⟩ := h
  change 0 ≤ x ∧ x ≤ 1 at hx
  change 0 ≤ y ∧ y ≤ 1 at hy
  change 0 ≤ u ∧ u ≤ 1 at hu
  change 0 ≤ v ∧ v ≤ 1 at hv
  omega

#print axioms repeated_of_shift
#print axioms chain_strict
#print axioms chain_repeated
#print axioms repeated_sums_of_chain
#print axioms popular_shift_repeated_sums
#print axioms interval_repeated_sum_iff
#print axioms interval_shift_start_iff
#print axioms two_point_no_repeat

end RepeatedSumChain
