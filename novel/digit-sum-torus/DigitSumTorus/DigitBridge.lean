/-
SPDX-License-Identifier: Apache-2.0
Independent Lean implementation by Sven Hardy Benson (AI-assisted).

Uses native Mathlib Nat.digits and Nat.ofDigits. Related digit-sum bounds
are developed by Samuel Schlesinger in CslibFrontier.Foundations.Data.Nat.DigitSum
(cslib-community/cslib-frontier@f1d52996fbaf2e2d01535ef0b9946de8fd190b1a).
No code from that module is copied or imported.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

namespace DigitSumTorus

/-- The value of a list of exponents, with repetition permitted. -/
def powerSum (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => B ^ a + powerSum B xs

theorem powerSum_append (B : ℕ) (xs ys : List ℕ) :
    powerSum B (xs ++ ys) = powerSum B xs + powerSum B ys := by
  induction xs with
  | nil => simp [powerSum]
  | cons a xs ih => simp [powerSum, ih, Nat.add_assoc]

theorem powerSum_replicate (B m e : ℕ) :
    powerSum B (List.replicate m e) = m * B ^ e := by
  induction m with
  | zero => simp [powerSum]
  | succ m ih =>
    simp only [List.replicate_succ, powerSum, ih, Nat.succ_mul]
    omega

theorem powerSum_succ (B : ℕ) (xs : List ℕ) :
    powerSum B (xs.map Nat.succ) = B * powerSum B xs := by
  induction xs with
  | nil => simp [powerSum]
  | cons a xs ih =>
    simp only [List.map_cons, powerSum, ih, Nat.pow_succ]
    ring

/-- Expand each digit into that many repeated copies of its position. -/
def expandDigits : List ℕ → List ℕ
  | [] => []
  | d :: ds => List.replicate d 0 ++ (expandDigits ds).map Nat.succ

theorem expandDigits_length (ds : List ℕ) :
    (expandDigits ds).length = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [expandDigits, ih]

theorem expandDigits_value (B : ℕ) (ds : List ℕ) :
    powerSum B (expandDigits ds) = Nat.ofDigits B ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [expandDigits, powerSum_append, powerSum_replicate, powerSum_succ, ih]
    simp [Nat.ofDigits]

/-- The canonical digit sum is realized by a list of repeated powers. -/
theorem exists_canonical_powerSum (B n : ℕ) :
    ∃ xs : List ℕ, xs.length = (Nat.digits B n).sum ∧ powerSum B xs = n :=
  ⟨expandDigits (Nat.digits B n), expandDigits_length _,
    (expandDigits_value B _).trans (Nat.ofDigits_digits B n)⟩

/-- At bases at least two, no summand has value less than one. -/
theorem length_le_powerSum {B : ℕ} (hB : 1 < B) (xs : List ℕ) :
    xs.length ≤ powerSum B xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have hp : 0 < B ^ a := pow_pos (by omega) _
    simp only [List.length_cons, powerSum]
    omega

/-- Number of terms of exponent zero in an arbitrary exponent list. -/
def zeroCount : List ℕ → ℕ
  | [] => 0
  | 0 :: xs => zeroCount xs + 1
  | (_ + 1) :: xs => zeroCount xs

/-- Remove zero exponents and decrease each positive exponent by one. -/
def predPositive : List ℕ → List ℕ
  | [] => []
  | 0 :: xs => predPositive xs
  | (a + 1) :: xs => a :: predPositive xs

theorem split_count (xs : List ℕ) :
    zeroCount xs + (predPositive xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [zeroCount, predPositive, List.length_cons] <;> omega

theorem split_value (B : ℕ) (xs : List ℕ) :
    powerSum B xs = zeroCount xs + B * powerSum B (predPositive xs) := by
  induction xs with
  | nil => simp [powerSum, zeroCount, predPositive]
  | cons a xs ih =>
    cases a with
    | zero =>
      simp only [powerSum, zeroCount, predPositive, pow_zero]
      rw [ih]
      omega
    | succ a =>
      simp only [powerSum, zeroCount, predPositive, Nat.pow_succ]
      rw [ih]
      ring

/-- Carrying the zero-exponent terms into the next position cannot increase
their count. The proof uses ordinary division with remainder on each digit,
rather than any preexisting subadditivity theorem. -/
theorem digitSum_le_powerCount {B : ℕ} (hB : 1 < B) (n : ℕ) :
    ∀ xs : List ℕ, powerSum B xs = n → (Nat.digits B n).sum ≤ xs.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hval
    by_cases hzero : n = 0
    · simpa only [hzero, Nat.digits_zero, List.sum_nil] using (Nat.zero_le xs.length)
    let z := zeroCount xs
    let ys := predPositive xs
    let ws := List.replicate (z / B) 0 ++ ys
    have hcnt : z + ys.length = xs.length := split_count xs
    have hv : n = z + B * powerSum B ys := hval.symm.trans (split_value B xs)
    have hwval : powerSum B ws = z / B + powerSum B ys := by
      simp [ws, powerSum_append, powerSum_replicate]
    have hwlen : ws.length = z / B + ys.length := by simp [ws]
    have hdecomp : n = z % B + B * powerSum B ws := by
      rw [hwval, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
      exact hv
    have hmul := Nat.mul_le_mul_right (powerSum B ws) (show 2 ≤ B by omega)
    have hlt : powerSum B ws < n := by omega
    have hnonzero : z % B ≠ 0 ∨ powerSum B ws ≠ 0 := by
      by_cases hz : z % B = 0
      · right
        intro h
        apply hzero
        simpa [hz, h] using hdecomp
      · exact Or.inl hz
    have hdigits := Nat.digits_add B hB (z % B) (powerSum B ws)
      (Nat.mod_lt _ (by omega)) hnonzero
    have hI := ih _ hlt ws rfl
    have hq := Nat.mul_le_mul_right (z / B) (show 1 ≤ B by omega)
    simp only [one_mul] at hq
    have hz := Nat.mod_add_div z B
    have hbound : z % B + z / B ≤ z := by omega
    rw [hdecomp, hdigits, List.sum_cons]
    omega

private theorem base_modEq_one {B : ℕ} (hB : 1 < B) : B ≡ 1 [MOD B - 1] := by
  change B % (B - 1) = 1 % (B - 1)
  calc
    _ = ((B - 1) + 1) % (B - 1) := congrArg (fun x : ℕ => x % (B - 1)) (by omega)
    _ = _ := by simp

/-- Every power has residue one modulo B-1, hence so does each counted term. -/
theorem powerSum_modEq_length {B : ℕ} (hB : 1 < B) (xs : List ℕ) :
    powerSum B xs ≡ xs.length [MOD B - 1] := by
  induction xs with
  | nil => exact Nat.ModEq.refl _
  | cons a xs ih =>
    have h := ((base_modEq_one hB).pow a).add ih
    simpa [powerSum, Nat.add_comm] using h

/-- Native positional value preserves the residue of the digit sum modulo B-1. -/
theorem digitSum_modEq {B : ℕ} (hB : 1 < B) (n : ℕ) :
    n ≡ (Nat.digits B n).sum [MOD B - 1] := by
  simpa only [Nat.ofDigits_digits, Nat.ofDigits_one] using
    Nat.ofDigits_modEq' B 1 (B - 1) (base_modEq_one hB) (Nat.digits B n)

/-- If the number of summands is smaller than their value, some exponent is
positive; replace one base power by B copies of the preceding power. -/
theorem split_one_power {B : ℕ} (hB : 1 < B) (xs : List ℕ)
    (hlt : xs.length < powerSum B xs) :
    ∃ ys : List ℕ, ys.length = xs.length + (B - 1) ∧
      powerSum B ys = powerSum B xs := by
  induction xs with
  | nil => simp [powerSum] at hlt
  | cons a xs ih =>
    cases a with
    | zero =>
      have h : xs.length < powerSum B xs := by
        simp only [List.length_cons, powerSum, pow_zero] at hlt
        omega
      obtain ⟨ys, hn, hv⟩ := ih h
      refine ⟨0 :: ys, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [powerSum, hv]
    | succ a =>
      refine ⟨List.replicate B a ++ xs, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_cons]
        omega
      · rw [powerSum_append, powerSum_replicate]
        simp only [powerSum, Nat.pow_succ]
        ring

/-- Every admissible finite number of splits can be achieved without exceeding
the all-ones representation. -/
theorem extend_powerCount {B : ℕ} (hB : 1 < B) (d : ℕ) (xs : List ℕ)
    (hcap : xs.length + (B - 1) * d ≤ powerSum B xs) :
    ∃ ys : List ℕ, ys.length = xs.length + (B - 1) * d ∧
      powerSum B ys = powerSum B xs := by
  induction d generalizing xs with
  | zero => exact ⟨xs, by simp, rfl⟩
  | succ d ih =>
    rw [Nat.mul_succ] at hcap ⊢
    have hlt : xs.length < powerSum B xs := by omega
    obtain ⟨ys, hn, hv⟩ := split_one_power hB xs hlt
    have hcap' : ys.length + (B - 1) * d ≤ powerSum B ys := by rw [hn, hv]; omega
    obtain ⟨zs, hlen, hval⟩ := ih ys hcap'
    exact ⟨zs, by omega, hval.trans hv⟩

/-- Exact spectrum of the number of powers in a representation. Repetition,
zero, and nonprime bases are allowed. For n=0 the only count is zero. -/
theorem exists_powerCount_iff {B : ℕ} (hB : 1 < B) (n m : ℕ) :
    (∃ xs : List ℕ, xs.length = m ∧ powerSum B xs = n) ↔
      (Nat.digits B n).sum ≤ m ∧ m ≤ n ∧ m ≡ (Nat.digits B n).sum [MOD B - 1] := by
  constructor
  · rintro ⟨xs, hm, hn⟩
    have hlow := digitSum_le_powerCount hB n xs hn
    have hhigh := length_le_powerSum hB xs
    have hmod := powerSum_modEq_length hB xs
    rw [hm, hn] at hhigh hmod
    exact ⟨by simpa only [hm] using hlow, hhigh, hmod.symm.trans (digitSum_modEq hB n)⟩
  · rintro ⟨hlow, hhigh, hmod⟩
    obtain ⟨xs, hlen, hval⟩ := exists_canonical_powerSum B n
    obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hlow).mp hmod.symm
    have hm : m = xs.length + (B - 1) * d := by omega
    obtain ⟨ys, hy, hv⟩ := extend_powerCount hB d xs (by rw [← hm, hval]; exact hhigh)
    exact ⟨ys, hy.trans hm.symm, hv.trans hval⟩

/-- A positive value has a nonzero digit sum. -/
theorem digitSum_pos_of_pos (B n : ℕ) (hn : 0 < n) : 0 < (Nat.digits B n).sum := by
  obtain ⟨xs, hlen, hv⟩ := exists_canonical_powerSum B n
  by_contra h
  have hz : xs.length = 0 := by omega
  have he := List.eq_nil_of_length_eq_zero hz
  rw [he] at hv
  simp only [powerSum] at hv
  omega

/-- If there are fewer summands than the base, no carry is possible. -/
theorem no_carry_powerCount {B : ℕ} (hB : 1 < B) {xs : List ℕ}
    (hsmall : xs.length < B) :
    (Nat.digits B (powerSum B xs)).sum = xs.length := by
  have hlow := digitSum_le_powerCount hB _ xs rfl
  by_contra hne
  have hlt := lt_of_le_of_ne hlow hne
  have hlpos : 0 < xs.length := by omega
  have hpos : 0 < powerSum B xs := lt_of_lt_of_le hlpos (length_le_powerSum hB xs)
  have hspos := digitSum_pos_of_pos B _ hpos
  have hm := ((powerSum_modEq_length hB xs).symm.trans
    (digitSum_modEq hB (powerSum B xs))).symm
  have hstep := Nat.ModEq.add_le_of_lt hm hlt
  omega

/-- Exact four-term bridge, with repeated exponents and arbitrary order. -/
theorem digitSum_four_iff {B n : ℕ} (hB : 4 < B) :
    (Nat.digits B n).sum = 4 ↔
      ∃ a b c d : ℕ, n = B ^ a + B ^ b + B ^ c + B ^ d := by
  constructor
  · intro h
    obtain ⟨xs, hlen, hv⟩ := exists_canonical_powerSum B n
    rw [h] at hlen
    rcases xs with _ | ⟨a, xs⟩
    · simp at hlen
    rcases xs with _ | ⟨b, xs⟩
    · simp at hlen
    rcases xs with _ | ⟨c, xs⟩
    · simp at hlen
    rcases xs with _ | ⟨d, xs⟩
    · simp at hlen
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst xs
    refine ⟨a, b, c, d, ?_⟩
    simp only [powerSum, Nat.add_zero] at hv
    omega
  · rintro ⟨a, b, c, d, rfl⟩
    have h := no_carry_powerCount (xs := [a, b, c, d]) (by omega : 1 < B)
      (by simpa using hB)
    have hv : powerSum B [a, b, c, d] = B ^ a + B ^ b + B ^ c + B ^ d := by
      simp only [powerSum, Nat.add_zero, Nat.add_assoc]
    rw [hv] at h
    simpa only [List.length_cons, List.length_nil] using h

/-- If the integer is not divisible by the base, at least one of its four
power summands has exponent zero. This is the exact no-common-factor bridge;
the divisible case requires a separate valuation argument. -/
theorem digitSum_four_normalized_of_not_dvd {B n : ℕ} (hB : 4 < B) (hnd : ¬ B ∣ n)
    (h : (Nat.digits B n).sum = 4) :
    ∃ a b c : ℕ, n = 1 + B ^ a + B ^ b + B ^ c := by
  obtain ⟨a, b, c, d, heq⟩ := (digitSum_four_iff hB).mp h
  by_cases ha : a = 0
  · exact ⟨b, c, d, by simpa only [ha, pow_zero] using heq⟩
  by_cases hb : b = 0
  · refine ⟨a, c, d, ?_⟩
    simp only [hb, pow_zero] at heq
    omega
  by_cases hc : c = 0
  · refine ⟨a, b, d, ?_⟩
    simp only [hc, pow_zero] at heq
    omega
  by_cases hd : d = 0
  · refine ⟨a, b, c, ?_⟩
    simp only [hd, pow_zero] at heq
    omega
  have hdiv (e : ℕ) (he : e ≠ 0) : B ∣ B ^ e := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    exact ⟨B ^ j, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  apply False.elim
  apply hnd
  rw [heq]
  exact dvd_add (dvd_add (dvd_add (hdiv a ha) (hdiv b hb)) (hdiv c hc)) (hdiv d hd)

/-- The base-12 restart square really has digit sum four. -/
theorem restart1729_digitSum : (Nat.digits 12 ((1729 : ℕ) ^ 2)).sum = 4 := by
  decide +kernel

/-- Four terms in base four may carry, so the strict base hypothesis is needed. -/
theorem base4_carry : powerSum 4 [0, 0, 0, 0] = 4 ∧
    (Nat.digits 4 (powerSum 4 [0, 0, 0, 0])).sum = 1 := by
  decide +kernel

end DigitSumTorus
