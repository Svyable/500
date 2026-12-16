/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Bounds.Defs

/-!
# From the bitmask certificates to the set-family statement

The certificate files `E13`, `E14` and `E17Main` work with lists of natural
numbers below `2 ^ n`, read as bitmasks, with "disjoint" meaning `a &&& b = 0`.
This file proves, once and for all `n` and `v`, that the bitmask statement
"every duplicate-free list of masks below `2 ^ n` with no four distinct
pairwise disjoint members has length at most `v`, and some such list has
length exactly `v`" implies `IsGreatest (matchingFreeSizes n 4) v` for
families of subsets of `Fin n`. The translation is `dec n m`, the set of
`i : Fin n` with bit `i` of `m` set, which is a bijection from masks below
`2 ^ n` onto `Finset (Fin n)` that turns `&&& = 0` into `Disjoint`.

The two definitions below are copied verbatim from `Challenge`.
-/

namespace Kleitman

/-- `F` has no `s` distinct members that are pairwise disjoint. -/
def NoMatching (n s : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ M ⊆ F, M.card = s → ¬ (M : Set (Finset (Fin n))).PairwiseDisjoint id

/-- Sizes of families of subsets of `Fin n` with no `s` pairwise disjoint
members. Its greatest element is `e(n, s)`. -/
def matchingFreeSizes (n s : ℕ) : Set ℕ :=
  {k | ∃ F : Finset (Finset (Fin n)), NoMatching n s F ∧ F.card = k}

/-- The bitmask predicate used by the certificate files (there it is written
with `Disj a b := a &&& b = 0`). -/
def MaskNo4 (F : List ℕ) : Prop :=
  ∀ a b c d, a ∈ F → b ∈ F → c ∈ F → d ∈ F →
    a &&& b = 0 → a &&& c = 0 → a &&& d = 0 → b &&& c = 0 → b &&& d = 0 →
    c &&& d = 0 →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False

/-- The subset of `Fin n` coded by the bitmask `m`. -/
def dec (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)

theorem mem_dec {n m : ℕ} (i : Fin n) : i ∈ dec n m ↔ m.testBit i.val = true := by
  simp [dec]

theorem mem_dec' {n m i : ℕ} (hi : i < n) :
    (⟨i, hi⟩ : Fin n) ∈ dec n m ↔ m.testBit i = true := by
  simp [dec]

theorem testBit_high {n m i : ℕ} (hm : m < 2 ^ n) (hi : n ≤ i) :
    m.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))

theorem dec_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : dec n a = dec n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h1 : a.testBit i = true ↔ b.testBit i = true := by
      rw [← mem_dec' hi, ← mem_dec' hi, h]
    revert h1
    cases a.testBit i <;> cases b.testBit i <;> simp
  · rw [testBit_high ha (Nat.le_of_not_lt hi), testBit_high hb (Nat.le_of_not_lt hi)]

theorem disjoint_dec_iff {n a b : ℕ} (ha : a < 2 ^ n) :
    Disjoint (dec n a) (dec n b) ↔ a &&& b = 0 := by
  constructor
  · intro hd
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < n
    · have hx : a.testBit i = true → ¬ b.testBit i = true := by
        intro h1 h2
        exact Finset.disjoint_left.mp hd ((mem_dec' hi).mpr h1) ((mem_dec' hi).mpr h2)
      revert hx
      cases a.testBit i <;> cases b.testBit i <;> simp
    · simp [testBit_high ha (Nat.le_of_not_lt hi)]
  · intro h0
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have h : (a &&& b).testBit x.val = (0 : ℕ).testBit x.val := by rw [h0]
    rw [Nat.testBit_and, Nat.zero_testBit, (mem_dec x).mp hxa, (mem_dec x).mp hxb] at h
    exact absurd h (by decide)

theorem image_dec_range (n : ℕ) :
    (Finset.range (2 ^ n)).image (dec n) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn, Finset.card_range, Fintype.card_finset, Fintype.card_fin]
  intro a ha b hb h
  exact dec_inj (Finset.mem_range.mp (Finset.mem_coe.mp ha))
    (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h

theorem exists_dec {n : ℕ} (A : Finset (Fin n)) : ∃ m, m < 2 ^ n ∧ dec n m = A := by
  have hA : A ∈ (Finset.range (2 ^ n)).image (dec n) := by
    rw [image_dec_range]
    exact Finset.mem_univ A
  obtain ⟨m, hm, hmA⟩ := Finset.mem_image.mp hA
  exact ⟨m, Finset.mem_range.mp hm, hmA⟩

theorem dec_ne {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : a ≠ b) :
    dec n a ≠ dec n b :=
  fun e => h (dec_inj ha hb e)

/-- Upper bound: the bitmask bound gives the set-family bound. -/
theorem card_le_of_mask {n v : ℕ}
    (hup : ∀ L : List ℕ, L.Nodup → (∀ m ∈ L, m < 2 ^ n) → MaskNo4 L → L.length ≤ v)
    (F : Finset (Finset (Fin n))) (hF : NoMatching n 4 F) : F.card ≤ v := by
  let S : Finset ℕ := (Finset.range (2 ^ n)).filter (fun m => dec n m ∈ F)
  have memS : ∀ x, x ∈ S → x < 2 ^ n ∧ dec n x ∈ F := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact ⟨Finset.mem_range.mp hx'.1, hx'.2⟩
  have hinj : Set.InjOn (dec n) (S : Set ℕ) := by
    intro a ha b hb h
    exact dec_inj (memS a (Finset.mem_coe.mp ha)).1 (memS b (Finset.mem_coe.mp hb)).1 h
  have himg : S.image (dec n) = F := by
    ext A
    constructor
    · intro hA
      obtain ⟨m, hm, hmA⟩ := Finset.mem_image.mp hA
      rw [← hmA]
      exact (memS m hm).2
    · intro hA
      obtain ⟨m, hm, hmA⟩ := exists_dec A
      refine Finset.mem_image.mpr ⟨m, ?_, hmA⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, ?_⟩
      rw [hmA]
      exact hA
  have hcard : F.card = S.card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  rw [hcard, ← Finset.length_toList]
  apply hup
  · exact Finset.nodup_toList S
  · intro m hm
    exact (memS m (Finset.mem_toList.mp hm)).1
  · intro a b c d ha hb hc hd hab hac had hbc hbd hcd nab nac nad nbc nbd ncd
    obtain ⟨ha1, ha2⟩ := memS a (Finset.mem_toList.mp ha)
    obtain ⟨hb1, hb2⟩ := memS b (Finset.mem_toList.mp hb)
    obtain ⟨hc1, hc2⟩ := memS c (Finset.mem_toList.mp hc)
    obtain ⟨hd1, hd2⟩ := memS d (Finset.mem_toList.mp hd)
    have dab := (disjoint_dec_iff (b := b) ha1).mpr hab
    have dac := (disjoint_dec_iff (b := c) ha1).mpr hac
    have dad := (disjoint_dec_iff (b := d) ha1).mpr had
    have dbc := (disjoint_dec_iff (b := c) hb1).mpr hbc
    have dbd := (disjoint_dec_iff (b := d) hb1).mpr hbd
    have dcd := (disjoint_dec_iff (b := d) hc1).mpr hcd
    have hsub : ({dec n a, dec n b, dec n c, dec n d} : Finset (Finset (Fin n))) ⊆ F := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with h | h | h | h <;> rw [h] <;> assumption
    have hcard4 : ({dec n a, dec n b, dec n c, dec n d} : Finset (Finset (Fin n))).card = 4 :=
      Finset.card_eq_four.mpr ⟨_, _, _, _, dec_ne ha1 hb1 nab, dec_ne ha1 hc1 nac,
        dec_ne ha1 hd1 nad, dec_ne hb1 hc1 nbc, dec_ne hb1 hd1 nbd, dec_ne hc1 hd1 ncd, rfl⟩
    apply hF _ hsub hcard4
    intro X hX Y hY hXY
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    show Disjoint X Y
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hXY
      | exact dab | exact dac | exact dad | exact dbc | exact dbd | exact dcd
      | exact dab.symm | exact dac.symm | exact dad.symm | exact dbc.symm
      | exact dbd.symm | exact dcd.symm

/-- Lower bound: an attaining bitmask list gives an attaining family. -/
theorem mem_of_mask {n v : ℕ}
    (hex : ∃ L : List ℕ, L.Nodup ∧ (∀ m ∈ L, m < 2 ^ n) ∧ MaskNo4 L ∧ L.length = v) :
    v ∈ matchingFreeSizes n 4 := by
  obtain ⟨L, hnd, hlt, hno, hlen⟩ := hex
  show ∃ F : Finset (Finset (Fin n)), NoMatching n 4 F ∧ F.card = v
  refine ⟨L.toFinset.image (dec n), ?_, ?_⟩
  · intro M hM hcard hpd
    obtain ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hMeq⟩ := Finset.card_eq_four.mp hcard
    have pre : ∀ X ∈ M, ∃ m, m ∈ L ∧ m < 2 ^ n ∧ dec n m = X := by
      intro X hX
      obtain ⟨m, hm, hmX⟩ := Finset.mem_image.mp (hM hX)
      have hmL := List.mem_toFinset.mp hm
      exact ⟨m, hmL, hlt m hmL, hmX⟩
    have hxM : x ∈ M := by rw [hMeq]; simp
    have hyM : y ∈ M := by rw [hMeq]; simp
    have hzM : z ∈ M := by rw [hMeq]; simp
    have hwM : w ∈ M := by rw [hMeq]; simp
    obtain ⟨a, haL, ha, hax⟩ := pre x hxM
    obtain ⟨b, hbL, hb, hby⟩ := pre y hyM
    obtain ⟨c, hcL, hc, hcz⟩ := pre z hzM
    obtain ⟨d, hdL, hd, hdw⟩ := pre w hwM
    have dj : ∀ {X Y : Finset (Fin n)}, X ∈ M → Y ∈ M → X ≠ Y → Disjoint X Y :=
      fun hX hY hXY => hpd.disjoint_of_ne (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hXY
    have bits : ∀ {p q : ℕ} {X Y : Finset (Fin n)}, p < 2 ^ n → dec n p = X →
        dec n q = Y → X ∈ M → Y ∈ M → X ≠ Y → p &&& q = 0 := by
      intro p q X Y hp hpX hqY hX hY hXY
      rw [← disjoint_dec_iff (b := q) hp, hpX, hqY]
      exact dj hX hY hXY
    have neq : ∀ {p q : ℕ} {X Y : Finset (Fin n)}, dec n p = X → dec n q = Y →
        X ≠ Y → p ≠ q := by
      intro p q X Y hpX hqY hXY hpq
      apply hXY
      rw [← hpX, ← hqY, hpq]
    exact hno a b c d haL hbL hcL hdL
      (bits ha hax hby hxM hyM hxy) (bits ha hax hcz hxM hzM hxz)
      (bits ha hax hdw hxM hwM hxw) (bits hb hby hcz hyM hzM hyz)
      (bits hb hby hdw hyM hwM hyw) (bits hc hcz hdw hzM hwM hzw)
      (neq hax hby hxy) (neq hax hcz hxz) (neq hax hdw hxw)
      (neq hby hcz hyz) (neq hby hdw hyw) (neq hcz hdw hzw)
  · rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd, hlen]
    intro p hp q hq h
    exact dec_inj (hlt p (List.mem_toFinset.mp (Finset.mem_coe.mp hp)))
      (hlt q (List.mem_toFinset.mp (Finset.mem_coe.mp hq))) h

/-- The transfer: the bitmask statement proved by each certificate gives
`e(n, 4) = v` for families of subsets of `Fin n`. -/
theorem isGreatest_of_mask {n v : ℕ}
    (hup : ∀ L : List ℕ, L.Nodup → (∀ m ∈ L, m < 2 ^ n) → MaskNo4 L → L.length ≤ v)
    (hex : ∃ L : List ℕ, L.Nodup ∧ (∀ m ∈ L, m < 2 ^ n) ∧ MaskNo4 L ∧ L.length = v) :
    IsGreatest (matchingFreeSizes n 4) v := by
  refine ⟨mem_of_mask hex, ?_⟩
  intro k hk
  obtain ⟨F, hF, hFk⟩ := hk
  rw [← hFk]
  exact card_le_of_mask hup F hF

end Kleitman
