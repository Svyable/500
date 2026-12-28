module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

/- Adapted and combined for Y(1,10) ≥ 58 from Hughes (81aca25) and Svyable/500 #361. Apache-2.0. -/
@[expose] public section

section
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors, Tyler B. Hughes

Notice of modifications (Apache License, Version 2.0, Section 4(b)-(c)):
The definitions `IsDGRFamily`, `HasDGRIn`, and `IsLeastDGRScope` are adapted from
`google-deepmind/formal-conjectures`
(`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, commit
`599cfdfc8758`, Apache-2.0). Local additions and modifications place them in
`namespace DisjointGolombRulersRefutation` with self-contained `IsSidon` and add
the explicit counterexample sets (`dgrA0`, `dgrA1`), optimal rulers (`ruler0A`,
`ruler0B`), and monotonicity/translation/reflection lemmas.
-/


/-!
# Definitions for Disjoint Golomb Rulers (`DisjointGolombRulersRefutation.Defs`)

Core definitions matching Xiu–Fan–Liang (2014, arXiv:1405.4535, Conjecture 1) and
Xu–Xiu–Fan–Liang (2024, arXiv:2409.14409, Conjecture 1), with `IsDGRFamily`, `HasDGRIn`,
and `IsLeastDGRScope` adapted from the upstream Google DeepMind Formal Conjectures
specification (`google-deepmind/formal-conjectures`, commit `599cfdfc8758`,
`FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean`, Apache-2.0; zero imports):
* `IsSidon` (Golomb ruler / Sidon set predicate on `Set ℕ`),
* `IsDGRFamily` (a family of `I` pairwise disjoint `J`-mark Golomb rulers inside `A`),
* `HasDGRIn` (existence of such a family in `A`),
* `IsLeastDGRScope` (exact characterization of `H(I, J)` as the least positive integer `N`
  such that `{1, ..., N}` admits an `(I, J)`-DGR family),
* Explicit counterexample sets `dgrA0 = {1, ..., 47} \ {2}` (`|dgrA0| = 46`, for `(I, J) = (2, 9)`)
  and `dgrA1 = {1, ..., 58} \ {3, 56}` (`|dgrA1| = 56`, for `(I, J) = (1, 10)`).
-/


namespace DisjointGolombRulersRefutation

open Finset

/-- A set `A` in an additive magma is a Sidon set (equivalently, when finite in `ℕ`, a Golomb
ruler) if every pairwise sum determines its summands up to order. -/
def IsSidon {α : Type*} [Add α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- A family of `I` pairwise disjoint `J`-mark Golomb rulers contained in the finite set `A`. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

instance instDecidableIsSidonFinset (r : Finset ℕ) : Decidable (IsSidon (r : Set ℕ)) := by
  unfold IsSidon
  infer_instance

instance instDecidableIsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) :
    Decidable (IsDGRFamily I J A R) := by
  unfold IsDGRFamily
  infer_instance

/-- The set `A` contains `I` pairwise disjoint `J`-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

/-- The interval `{1, ..., N}` is the smallest positive interval admitting `I` disjoint
`J`-mark Golomb rulers (so `N = H(I, J)`). -/
def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

/-- The 46-element positive integer set `{1, ..., 47} \ {2}` refuting Conjecture 1 at
`(I, J) = (2, 9)`. -/
def dgrA0 : Finset ℕ := (Finset.Icc 1 47).erase 2

/-- The 56-element positive integer set `{1, ..., 58} \ {3, 56}` refuting Conjecture 1 at
`(I, J) = (1, 10)`. -/
def dgrA1 : Finset ℕ := ((Finset.Icc 1 58).erase 3).erase 56

/-- The two optimal 9-mark Golomb rulers in `{0, ..., 44}` (reflections of each other). -/
def ruler0A : Finset ℕ := {0, 1, 5, 12, 25, 27, 35, 41, 44}
def ruler0B : Finset ℕ := {0, 3, 9, 17, 19, 32, 39, 43, 44}

/-- Holding an `(I, J)`-DGR family is monotone in the ambient set `A`. -/
lemma hasDGRIn_mono {I J : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (h : HasDGRIn I J A) :
    HasDGRIn I J B := by
  obtain ⟨R, hc, hm, hd⟩ := h
  exact ⟨R, hc, fun r hr => ⟨(hm r hr).1.trans hAB, (hm r hr).2⟩, hd⟩

/-- Translation of a Sidon set by subtracting a lower bound preserves the Sidon property. -/
lemma isSidon_sub_const {S : Set ℕ} (hS : IsSidon S) {c : ℕ} (hle : ∀ x ∈ S, c ≤ x) :
    IsSidon ((fun x => x - c) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsum
  dsimp only at hsum
  have hca := hle a ha; have hcb := hle b hb; have hcx := hle x hx; have hcy := hle y hy
  rcases hS a ha b hb x hx y hy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Reflection `x ↦ M - x` of a Sidon set bounded above by `M` preserves the Sidon property. -/
lemma isSidon_reflect {S : Set ℕ} (hS : IsSidon S) {M : ℕ} (hle : ∀ x ∈ S, x ≤ M) :
    IsSidon ((fun x => M - x) '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hsum
  dsimp only at hsum
  have hca := hle a ha; have hcb := hle b hb; have hcx := hle x hx; have hcy := hle y hy
  rcases hS a ha b hb x hx y hy (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end DisjointGolombRulersRefutation
end

section
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Modified: add normalized forbidden marks for the 57-element witness.
-/


/-!
# Pure-Kernel GMP Bitmask Engine and Linear Gap Bounds (`DisjointGolombRulersRefutation.Core`)

Provides:
1. Pure-kernel GMP bitmask operations (`hasBit`, `addMark`, `allRange`) and full soundness
   proofs (`addMark_sound`, `hasBit_false_of_fresh`, `maskExact_pair`) using only kernel
   GMP `Nat` arithmetic (`+`, `/`, `%`, `^`).
2. Generic sum-of-distinct-positive-integers lower bound (`sidon_list_sum_lb`) parameterized
   over `n : ℕ`, instantiated to both 9-mark (`sidon9_linear_bounds`) and 10-mark
   (`sidon10_linear_bounds`) Sidon sequences.
3. Factored chunkable outside-in checkers:
   * `checkAForLg1g8` / `checkAForLg1g8g2` (for 9-mark rulers in `[0, 44]`),
   * `checkBForG1g8` / `checkBForG1` (for 9-mark rulers in `[0, 45] \ forbB`),
   * `check10ForLg1g9` / `check10ForLg1g9g2` (for 10-mark rulers in `[0, L] \ forb`).
-/


namespace DisjointGolombRulersRefutation.Core

open Finset
open DisjointGolombRulersRefutation

/- ### 1. Pure-kernel GMP bitmask and range primitives -/

@[inline] def absDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

lemma absDiff_comm (a b : ℕ) : absDiff a b = absDiff b a := by
  unfold absDiff
  split_ifs <;> omega

lemma absDiff_eq_sub {a b : ℕ} (h : a ≤ b) : absDiff a b = b - a := by
  simp [absDiff, h]

@[inline] def hasBit (u d : ℕ) : Bool :=
  (u / 2 ^ d) % 2 == 1

lemma hasBit_pow2 (L d : ℕ) : hasBit (2 ^ L) d = (d == L) := by
  unfold hasBit
  rcases lt_trichotomy d L with hlt | rfl | hgt
  · have hne : (d == L) = false := beq_false_of_ne (by omega)
    rw [hne]
    have hpow : 2 ^ L = 2 ^ d * 2 ^ (L - d) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : 2 ^ L / 2 ^ d = 2 ^ (L - d) := by
      rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
    have heven : 2 ^ (L - d) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, L - d = k + 1 := ⟨L - d - 1, by omega⟩
      rw [hk, Nat.pow_succ]
      omega
    rw [hdiv, heven]
    rfl
  · simp [Nat.div_self (by positivity : 0 < 2 ^ d)]
  · have hne : (d == L) = false := beq_false_of_ne (by omega)
    rw [hne]
    have hlt2 : 2 ^ L < 2 ^ d := Nat.pow_lt_pow_right (by omega) hgt
    rw [Nat.div_eq_of_lt hlt2]
    rfl

lemma hasBit_add_pow2 {u d : ℕ} (hu : hasBit u d = false) (k : ℕ) :
    hasBit (u + 2 ^ d) k = (k == d || hasBit u k) := by
  have hu0 : (u / 2 ^ d) % 2 = 0 := by
    simp only [hasBit, beq_eq_false_iff_ne] at hu
    omega
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · have hne : (k == d) = false := beq_false_of_ne (by omega)
    rw [hne, Bool.false_or]
    unfold hasBit
    have hpow : 2 ^ d = 2 ^ k * 2 ^ (d - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv : (u + 2 ^ d) / 2 ^ k = u / 2 ^ k + 2 ^ (d - k) := by
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
    have heven : 2 ^ (d - k) % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, d - k = m + 1 := ⟨d - k - 1, by omega⟩
      rw [hm, Nat.pow_succ]
      omega
    rw [hdiv]
    congr 1
    omega
  · simp only [beq_self_eq_true, Bool.true_or, hasBit]
    rw [Nat.add_div_right _ (by positivity : 0 < 2 ^ k)]
    have : (u / 2 ^ k + 1) % 2 = 1 := by omega
    rw [this]
    rfl
  · have hne : (k == d) = false := beq_false_of_ne (by omega)
    rw [hne, Bool.false_or]
    unfold hasBit
    have hdiv_step : (u + 2 ^ d) / 2 ^ (d + 1) = u / 2 ^ (d + 1) := by
      have hpos1 : 0 < 2 ^ (d + 1) := by positivity
      have hpos0 : 0 < 2 ^ d := by positivity
      set q := u / 2 ^ (d + 1)
      set r := u % 2 ^ (d + 1)
      have hur : u = r + 2 ^ (d + 1) * q := (Nat.mod_add_div u (2 ^ (d + 1))).symm
      have hrlt : r < 2 ^ (d + 1) := Nat.mod_lt u hpos1
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, mul_comm]
      have hdiv_d : u / 2 ^ d = r / 2 ^ d + 2 * q := by
        calc u / 2 ^ d = (r + 2 ^ d * (2 * q)) / 2 ^ d := by
              congr 1; rw [hur, h2]; ring
          _ = r / 2 ^ d + 2 * q := Nat.add_mul_div_left _ _ hpos0
      have hr_div : r / 2 ^ d = 0 := by
        have hlt2 : r / 2 ^ d < 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos0, ← h2]
          exact hrlt
        have hmod0 : (r / 2 ^ d) % 2 = 0 := by
          have hsum0 : (r / 2 ^ d + 2 * q) % 2 = 0 := by rw [← hdiv_d]; exact hu0
          generalize r / 2 ^ d = t at hsum0 ⊢
          omega
        generalize r / 2 ^ d = t at hlt2 hmod0 ⊢
        omega
      have hr_lt_d : r < 2 ^ d := by
        by_contra hge
        have h1 : 1 ≤ r / 2 ^ d := Nat.div_pos (Nat.le_of_not_lt hge) hpos0
        omega
      have hr_add_lt : r + 2 ^ d < 2 ^ (d + 1) := by
        rw [h2]
        omega
      calc (u + 2 ^ d) / 2 ^ (d + 1)
          = ((r + 2 ^ d) + 2 ^ (d + 1) * q) / 2 ^ (d + 1) := by
            congr 1; rw [hur]; omega
        _ = (r + 2 ^ d) / 2 ^ (d + 1) + q := Nat.add_mul_div_left _ _ hpos1
        _ = q := by rw [Nat.div_eq_of_lt hr_add_lt, Nat.zero_add]
    have hk : 2 ^ k = 2 ^ (d + 1) * 2 ^ (k - (d + 1)) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_step]

def addMark (x : ℕ) : List ℕ → ℕ → Option ℕ
  | [], u => some u
  | m :: ms, u =>
    let p := 2 ^ absDiff x m
    if (u / p) % 2 == 1 then none
    else addMark x ms (u + p)

def allRangeGo : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, cur, f => f cur && allRangeGo n (cur + 1) f

def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  if lo ≤ hi then allRangeGo (hi - lo + 1) lo f else true

lemma allRange_go_eq_true :
    ∀ (n cur : ℕ) (f : ℕ → Bool),
      allRangeGo n cur f = true → ∀ x, cur ≤ x → x < cur + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, cur, f, h, x, h1, h2 => by
    simp only [allRangeGo, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact allRange_go_eq_true n (cur + 1) f h.2 x (by omega) (by omega)

lemma allRange_eq_true {lo hi : ℕ} {f : ℕ → Bool} (h : allRange lo hi f = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) : f x = true := by
  unfold allRange at h
  have hle : lo ≤ hi := hlo.trans hhi
  simp only [hle, ↓reduceIte] at h
  exact allRange_go_eq_true (hi - lo + 1) lo f h x hlo (by omega)

/- ### 2. Sidon sets and soundness of `addMark` -/

lemma sidon_diff_inj {S : Set ℕ} (hS : IsSidon S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (_hab : a ≠ b) (hcd : c ≠ d) (heq : absDiff a b = absDiff c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold absDiff at heq
  split_ifs at heq with h1 h2 h3
  · have hsum : b + c = d + a := by omega
    rcases hS b hb d hd c hc a ha hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : b + d = c + a := by omega
    rcases hS b hb c hc d hd a ha hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : a + c = d + b := by omega
    rcases hS a ha d hd c hc b hb hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega
  · have hsum : a + d = c + b := by omega
    rcases hS a ha c hc d hd b hb hsum with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> omega

def MaskExact (ms : List ℕ) (u : ℕ) : Prop :=
  ∀ d : ℕ, hasBit u d = true ↔ ∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = d

lemma maskExact_pair {L : ℕ} (hL : 0 < L) : MaskExact [0, L] (2 ^ L) := by
  intro d
  rw [hasBit_pow2]
  constructor
  · intro h
    have hd : d = L := beq_iff_eq.1 h
    rw [hd]
    refine ⟨0, by simp, L, by simp, by omega, by simp [absDiff]⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp [absDiff]
    · simp [absDiff, beq_iff_eq]
      omega
    · exact absurd rfl hab

lemma addMark_aux {S : Set ℕ} (hS : IsSidon S) {x : ℕ} (hx : x ∈ S) :
    ∀ (rem : List ℕ) (u : ℕ) (P : ℕ → Prop),
      rem.Nodup →
      (∀ m ∈ rem, m ∈ S) →
      x ∉ rem →
      (∀ d, hasBit u d = true ↔ P d) →
      (∀ m ∈ rem, ¬ P (absDiff x m)) →
      ∃ u', addMark x rem u = some u' ∧
        ∀ d, hasBit u' d = true ↔ P d ∨ ∃ m ∈ rem, absDiff x m = d
  | [], u, P, _, _, _, hu, _ => ⟨u, rfl, fun d => by simpa using hu d⟩
  | m :: rest, u, P, hnd, hsub, hxmem, hu, hnotP => by
    rw [List.nodup_cons] at hnd
    have hmS : m ∈ S := hsub m (by simp)
    have hxm : x ≠ m := fun h => hxmem (by simp [h])
    have hnotPm : ¬ P (absDiff x m) := hnotP m (by simp)
    have hbit0 : hasBit u (absDiff x m) = false := by
      cases hb : hasBit u (absDiff x m) with
      | false => rfl
      | true => exact absurd ((hu _).1 hb) hnotPm
    have hcond : ((u / 2 ^ absDiff x m) % 2 == 1) = false := hbit0
    let P' : ℕ → Prop := fun d => P d ∨ d = absDiff x m
    have hu' : ∀ d, hasBit (u + 2 ^ absDiff x m) d = true ↔ P' d := by
      intro d
      rw [hasBit_add_pow2 hbit0 d, Bool.or_eq_true, beq_iff_eq, hu d]
      tauto
    have hnotP' : ∀ m' ∈ rest, ¬ P' (absDiff x m') := by
      intro m' hm' hP'
      rcases hP' with h1 | h2
      · exact hnotP m' (by simp [hm']) h1
      · have hm'S : m' ∈ S := hsub m' (by simp [hm'])
        have hxm' : x ≠ m' := fun h => hxmem (by simp [h, hm'])
        have hmm' : m ≠ m' := fun h => hnd.1 (h ▸ hm')
        rcases sidon_diff_inj hS hx hm'S hx hmS hxm' hxm h2 with ⟨_, hEq⟩ | ⟨hEq, _⟩
        · exact hmm' hEq.symm
        · exact hxm hEq
    obtain ⟨u', hadd, hspec⟩ := addMark_aux hS hx rest (u + 2 ^ absDiff x m) P'
      hnd.2 (fun y hy => hsub y (by simp [hy])) (fun hx' => hxmem (by simp [hx'])) hu' hnotP'
    refine ⟨u', ?_, ?_⟩
    · simp only [addMark, hcond, Bool.false_eq_true, ↓reduceIte]
      exact hadd
    · intro d
      rw [hspec d]
      simp only [P', List.mem_cons]
      constructor
      · rintro ((h1 | rfl) | ⟨m', hm', rfl⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨m, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨m', Or.inr hm', rfl⟩
      · rintro (h1 | ⟨m', rfl | hm', rfl⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨m', hm', rfl⟩

lemma addMark_sound {S : Set ℕ} (hS : IsSidon S) {ms : List ℕ} {x u : ℕ}
    (hnd : ms.Nodup) (hsub : ∀ m ∈ ms, m ∈ S) (hx : x ∈ S) (hxms : x ∉ ms)
    (hu : MaskExact ms u) :
    ∃ u', addMark x ms u = some u' ∧ MaskExact (x :: ms) u' := by
  have hnotP : ∀ m ∈ ms, ¬ (∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = absDiff x m) := by
    rintro m hm ⟨a, ha, b, hb, hab, heq⟩
    have hxm : x ≠ m := fun h => hxms (h ▸ hm)
    rcases sidon_diff_inj hS (hsub a ha) (hsub b hb) hx (hsub m hm) hab hxm heq with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hxms (h1 ▸ ha)
    · exact hxms (h2 ▸ hb)
  obtain ⟨u', hadd, hspec⟩ := addMark_aux hS hx ms u
    (fun d => ∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ absDiff a b = d) hnd hsub hxms hu hnotP
  refine ⟨u', hadd, fun d => ?_⟩
  rw [hspec d]
  constructor
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact ⟨a, by simp [ha], b, by simp [hb], hab, rfl⟩
    · exact ⟨x, by simp, m, by simp [hm], fun h => hxms (h ▸ hm), rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inr ⟨b, hb, rfl⟩
    · exact Or.inr ⟨a, ha, absDiff_comm b a⟩
    · exact Or.inl ⟨a, ha, b, hb, hab, rfl⟩

lemma hasBit_false_of_fresh {S : Set ℕ} (hS : IsSidon S) {ms : List ℕ} {u x y : ℕ}
    (hsub : ∀ m ∈ ms, m ∈ S) (hu : MaskExact ms u)
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hxms : x ∉ ms) :
    hasBit u (absDiff x y) = false := by
  cases hb : hasBit u (absDiff x y) with
  | false => rfl
  | true =>
    obtain ⟨a, ha, b, hb', hab, heq⟩ := (hu _).1 hb
    rcases sidon_diff_inj hS (hsub a ha) (hsub b hb') hx hy hab hxy heq with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd (h1 ▸ ha) hxms
    · exact absurd (h2 ▸ hb') hxms

/-- All positive differences `y - x` for `x` appearing before `y` in `l`. -/
def listDiffs : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs.map (fun y => y - x) ++ listDiffs xs

lemma mem_listDiffs_of_lt {l : List ℕ} (hsort : l.Pairwise (· < ·)) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : b - a ∈ listDiffs l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [listDiffs, List.mem_append, List.mem_map]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · exact Or.inl ⟨b, hb', rfl⟩
    · rcases List.mem_cons.1 hb with rfl | hb'
      · have := hsort.1 a ha'; omega
      · exact Or.inr (ih hsort.2 ha' hb')

lemma listDiffs_nodup_inj {l : List ℕ} (hsort : l.Pairwise (· < ·)) (hnd : (listDiffs l).Nodup)
    {a b c d : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (hab : a < b) (hcd : c < d) (heq : b - a = d - c) : a = c ∧ b = d := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [listDiffs, List.nodup_append] at hnd
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · omega
      · rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨rfl, by omega⟩
        · rcases List.mem_cons.1 hd with rfl | hd'
          · have := hsort.1 c hc'; omega
          · exfalso
            have h1 : b - a ∈ xs.map (fun y => y - a) := List.mem_map.2 ⟨b, hb', rfl⟩
            have h2 : d - c ∈ listDiffs xs := mem_listDiffs_of_lt hsort.2 hc' hd' hcd
            rw [← heq] at h2
            exact hnd.2.2 _ h1 _ h2 rfl
    · rcases List.mem_cons.1 hb with rfl | hb'
      · have := hsort.1 a ha'; omega
      · rcases List.mem_cons.1 hc with rfl | hc'
        · rcases List.mem_cons.1 hd with rfl | hd'
          · omega
          · exfalso
            have h1 : d - c ∈ xs.map (fun y => y - c) := List.mem_map.2 ⟨d, hd', rfl⟩
            have h2 : b - a ∈ listDiffs xs := mem_listDiffs_of_lt hsort.2 ha' hb' hab
            rw [heq] at h2
            exact hnd.2.2 _ h1 _ h2 rfl
        · rcases List.mem_cons.1 hd with rfl | hd'
          · have := hsort.1 c hc'; omega
          · exact ih hsort.2 hnd.2.1 ha' hb' hc' hd'

/-- Pure-kernel certificate that a strictly increasing list of `k` marks forms a Sidon set
(`IsSidon (l.toFinset : Set ℕ)`). It generates the `O(k²)` positive pairwise differences
(`listDiffs l`) and checks uniqueness via `List.Nodup` (up to `Θ(k⁴)` equality comparisons
on the difference list). -/
lemma isSidon_of_listDiffs_nodup {l : List ℕ} (hsort : l.Pairwise (· < ·))
    (hnd : (listDiffs l).Nodup) : IsSidon (l.toFinset : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  simp only [mem_coe, List.mem_toFinset] at ha hb hc hd
  by_cases hac : a = c
  · exact Or.inl ⟨hac, by omega⟩
  · by_cases had : a = d
    · exact Or.inr ⟨had, by omega⟩
    · rcases lt_or_gt_of_ne hac with hlt | hgt
      · have hdb : d < b := by omega
        obtain ⟨h1, _⟩ := listDiffs_nodup_inj hsort hnd ha hc hd hb hlt hdb (by omega)
        exact absurd h1 had
      · have hbd : b < d := by omega
        obtain ⟨h1, _⟩ := listDiffs_nodup_inj hsort hnd hc ha hb hd hgt hbd (by omega)
        exact absurd h1 (by omega)

/- ### 3. Sum of distinct positive integers & linear gap-sum inequalities -/

lemma sum_distinct_pos :
    ∀ (n : ℕ) (D : Finset ℕ), D.card = n → (∀ d ∈ D, 0 < d) → n * (n + 1) ≤ 2 * D.sum id
  | 0, _, _, _ => by simp
  | n + 1, D, hcard, hpos => by
    have hne : D.Nonempty := card_pos.1 (by omega)
    let m := D.max' hne
    have hm : m ∈ D := max'_mem D hne
    have hle_m : n + 1 ≤ m := by
      have hsub : D ⊆ Icc 1 m := fun x hx => mem_Icc.2 ⟨hpos x hx, le_max' D x hx⟩
      have hc := card_le_card hsub
      simp only [Nat.card_Icc] at hc
      omega
    let D' := D.erase m
    have hc' : D'.card = n := by
      rw [card_erase_of_mem hm, hcard]
      omega
    have hih := sum_distinct_pos n D' hc' (fun x hx => hpos x (mem_of_mem_erase hx))
    have hsum : D'.sum id + m = D.sum id := sum_erase_add D id hm
    nlinarith

lemma sidon_list_sum_lb {n : ℕ} {a : Fin n → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (E : List (Fin n × Fin n))
    (hnd : E.Nodup) (hlt : ∀ p ∈ E, p.1 < p.2) :
    E.length * (E.length + 1) ≤ 2 * (E.map (fun p => a p.2 - a p.1)).sum := by
  let f : Fin n × Fin n → ℕ := fun p => a p.2 - a p.1
  have hinj : Set.InjOn f (E.toFinset : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    have hp' := hlt p (List.mem_toFinset.1 hp)
    have hq' := hlt q (List.mem_toFinset.1 hq)
    have h1 : a p.1 < a p.2 := hmono hp'
    have h2 : a q.1 < a q.2 := hmono hq'
    have hab : absDiff (a p.1) (a p.2) = absDiff (a q.1) (a q.2) := by
      rw [absDiff_eq_sub h1.le, absDiff_eq_sub h2.le]
      exact heq
    rcases sidon_diff_inj hS ⟨p.1, rfl⟩ ⟨p.2, rfl⟩ ⟨q.1, rfl⟩ ⟨q.2, rfl⟩
        (ne_of_lt h1) (ne_of_lt h2) hab with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Prod.ext (hmono.injective hA) (hmono.injective hB)
    · omega
  have hpos : ∀ d ∈ E.toFinset.image f, 0 < d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    have := hmono (hlt p (List.mem_toFinset.1 hp))
    dsimp only [f]
    omega
  have hcard : (E.toFinset.image f).card = E.length := by
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]
  have hsum : (E.toFinset.image f).sum id = (E.map f).sum := by
    rw [sum_image (fun x hx y hy => hinj hx hy)]
    simpa [id] using List.sum_toFinset f hnd
  have h := sum_distinct_pos E.length (E.toFinset.image f) hcard hpos
  rw [hsum] at h
  exact h

private lemma sidon_list_sum_lb_int {n : ℕ} {a : Fin n → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (E : List (Fin n × Fin n))
    (hnd : E.Nodup) (hlt : ∀ p ∈ E, p.1 < p.2) :
    ((E.length * (E.length + 1) : ℕ) : ℤ) ≤
      2 * (E.map (fun p => (a p.2 : ℤ) - (a p.1 : ℤ))).sum := by
  have hnat := sidon_list_sum_lb hmono hS E hnd hlt
  have hcast : ∀ (L : List (Fin n × Fin n)), (∀ p ∈ L, p.1 < p.2) →
      ((L.map (fun p => a p.2 - a p.1)).sum : ℤ) =
        (L.map (fun p => (a p.2 : ℤ) - (a p.1 : ℤ))).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have hp : a p.1 ≤ a p.2 := (hmono (hL p (by simp))).le
      rw [Nat.cast_sub hp, ih (fun q hq => hL q (by simp [hq]))]
  have hnat' : ((E.length * (E.length + 1) : ℕ) : ℤ) ≤
      2 * ((E.map (fun p => a p.2 - a p.1)).sum : ℤ) := by
    exact_mod_cast hnat
  rwa [← hcast E hlt]

/-- Elementary gap-sum inequalities for any strictly increasing 9-mark Sidon sequence
with `a 0 = 0` and `a 8 = L`. -/
lemma sidon9_linear_bounds {a : Fin 9 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    21 ≤ a 7 - a 1 ∧
    10 ≤ a 6 - a 2 ∧
    3 ≤ a 5 - a 3 ∧
    3 ≤ (a 1 - a 0) + (a 8 - a 7) ∧
    10 ≤ (a 1 - a 0) + (a 8 - a 7) + (a 2 - a 1) + (a 7 - a 6) ∧
    120 + (a 1 - a 0) + (a 8 - a 7) ≤ 3 * a 8 ∧
    231 + 3 * ((a 1 - a 0) + (a 8 - a 7)) + ((a 2 - a 1) + (a 7 - a 6)) ≤ 6 * a 8 ∧
    351 + 6 * ((a 1 - a 0) + (a 8 - a 7)) + 3 * ((a 2 - a 1) + (a 7 - a 6)) +
      ((a 3 - a 2) + (a 6 - a 5)) ≤ 10 * a 8 := by
  have h01 : a 0 ≤ a 1 := hmono.monotone (by decide)
  have h12 : a 1 ≤ a 2 := hmono.monotone (by decide)
  have h23 : a 2 ≤ a 3 := hmono.monotone (by decide)
  have h35 : a 3 ≤ a 5 := hmono.monotone (by decide)
  have h26 : a 2 ≤ a 6 := hmono.monotone (by decide)
  have h17 : a 1 ≤ a 7 := hmono.monotone (by decide)
  have h56 : a 5 ≤ a 6 := hmono.monotone (by decide)
  have h67 : a 6 ≤ a 7 := hmono.monotone (by decide)
  have h78 : a 7 ≤ a 8 := hmono.monotone (by decide)
  have ha0z : (a 0 : ℤ) = 0 := by exact_mod_cast ha0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h17]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h26]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(3, 4), (4, 5)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h35]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (7, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h78]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (7, 8), (1, 2), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h67, h78]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h78]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h67, h78]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h56, h67, h78]; linarith [h, ha0z]

/-- Elementary gap-sum inequalities for any strictly increasing 10-mark Sidon sequence
with `a 0 = 0` and `a 9 = L`, including nested inner-span inequalities on `a 1..a 8`
and `a 2..a 7`. -/
lemma sidon10_linear_bounds {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    31 ≤ a 8 - a 1 ∧
    15 ≤ a 7 - a 2 ∧
    6 ≤ a 6 - a 3 ∧
    3 ≤ (a 1 - a 0) + (a 9 - a 8) ∧
    153 + (a 1 - a 0) + (a 9 - a 8) ≤ 3 * a 9 ∧
    300 + 3 * ((a 1 - a 0) + (a 9 - a 8)) + ((a 2 - a 1) + (a 8 - a 7)) ≤ 6 * a 9 ∧
    465 + 6 * ((a 1 - a 0) + (a 9 - a 8)) + 3 * ((a 2 - a 1) + (a 8 - a 7)) +
      ((a 3 - a 2) + (a 7 - a 6)) ≤ 10 * a 9 ∧
    630 + 10 * ((a 1 - a 0) + (a 9 - a 8)) + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
      3 * ((a 3 - a 2) + (a 7 - a 6)) + ((a 4 - a 3) + (a 6 - a 5)) ≤ 15 * a 9 ∧
    91 + ((a 2 - a 1) + (a 8 - a 7)) ≤ 3 * (a 8 - a 1) ∧
    171 + 3 * ((a 2 - a 1) + (a 8 - a 7)) + ((a 3 - a 2) + (a 7 - a 6)) ≤ 6 * (a 8 - a 1) ∧
    253 + 6 * ((a 2 - a 1) + (a 8 - a 7)) + 3 * ((a 3 - a 2) + (a 7 - a 6)) +
      ((a 4 - a 3) + (a 6 - a 5)) ≤ 10 * (a 8 - a 1) ∧
    45 + ((a 3 - a 2) + (a 7 - a 6)) ≤ 3 * (a 7 - a 2) ∧
    78 + 3 * ((a 3 - a 2) + (a 7 - a 6)) + ((a 4 - a 3) + (a 6 - a 5)) ≤ 6 * (a 7 - a 2) := by
  have h01 : a 0 ≤ a 1 := hmono.monotone (by decide)
  have h12 : a 1 ≤ a 2 := hmono.monotone (by decide)
  have h23 : a 2 ≤ a 3 := hmono.monotone (by decide)
  have h34 : a 3 ≤ a 4 := hmono.monotone (by decide)
  have h56 : a 5 ≤ a 6 := hmono.monotone (by decide)
  have h67 : a 6 ≤ a 7 := hmono.monotone (by decide)
  have h78 : a 7 ≤ a 8 := hmono.monotone (by decide)
  have h89 : a 8 ≤ a 9 := hmono.monotone (by decide)
  have h18 : a 1 ≤ a 8 := hmono.monotone (by decide)
  have h27 : a 2 ≤ a 7 := hmono.monotone (by decide)
  have h36 : a 3 ≤ a 6 := hmono.monotone (by decide)
  have ha0z : (a 0 : ℤ) = 0 := by exact_mod_cast ha0
  have hin8_12 : 91 + ((a 2 - a 1) + (a 8 - a 7)) ≤ 3 * (a 8 - a 1) := by
    have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h78, h18]; linarith [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hin8_12, ?_, ?_, ?_, ?_⟩
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (7, 8)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    have hg : 3 ≤ (a 2 - a 1) + (a 8 - a 7) := by
      zify [h12, h78]; linarith [h]
    omega
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h27]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(3, 4), (4, 5), (5, 6)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h36]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (8, 9)] (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h89]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h67, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
       (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9),
       (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9),
       (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 9),
       (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h01, h12, h23, h34, h56, h67, h78, h89]; linarith [h, ha0z]
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (1, 4), (2, 5), (3, 6), (4, 7), (5, 8)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h23, h67, h78, h18]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
       (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8),
       (1, 4), (2, 5), (3, 6), (4, 7), (5, 8),
       (1, 5), (2, 6), (3, 7), (4, 8)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h12, h23, h34, h56, h67, h78, h18]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
       (2, 4), (3, 5), (4, 6), (5, 7)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h23, h67, h27]; linarith [h]
  · have h := sidon_list_sum_lb_int hmono hS
      [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
       (2, 4), (3, 5), (4, 6), (5, 7),
       (2, 5), (3, 6), (4, 7)]
      (by decide +kernel) (by decide +kernel)
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h
    norm_num at h
    zify [h23, h34, h56, h67, h27]; linarith [h]

/- ### 4. Chunkable pure-kernel checkers for 9-mark and 10-mark Sidon sets -/

/-- Inner step of Fact A (`[0, 44]`, 9 marks) for fixed `(L, g1, g8, g2)`. -/
def checkAForLg1g8g2 (L g1 g8 g2 : ℕ) : Bool :=
  let b2 := 6 * L - 231
  let b3 := 10 * L - 351
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  match addMark a1 m0 u0 with
  | none => true
  | some u1 =>
    if L ≤ g8 + a1 then true
    else
      let a7 := L - g8
      if a7 - a1 < 21 || hasBit u1 g8 then true
      else
        let m1 := a1 :: m0
        match addMark a7 m1 u1 with
        | none => true
        | some u2 =>
          let s1 := g1 + g8
          if b2 < 3 * s1 + 2 then true
          else
            let rb2 := b2 - 3 * s1
            let m2 := a7 :: m1
            let a2 := a1 + g2
            if a7 ≤ a2 || hasBit u2 g2 then true
            else
              match addMark a2 m2 u2 with
              | none => true
              | some u3 =>
                let m3 := a2 :: m2
                allRange 1 (rb2 - g2) fun g7 =>
                  if a7 ≤ g7 + a2 || hasBit u3 g7 then true
                  else
                    let a6 := a7 - g7
                    if a6 - a2 < 10 then true
                    else
                      match addMark a6 m3 u3 with
                      | none => true
                      | some u4 =>
                        let s2 := g2 + g7
                        if b3 < 6 * s1 + 3 * s2 + 2 then true
                        else
                          let rb3 := b3 - 6 * s1 - 3 * s2
                          let m4 := a6 :: m3
                          allRange 1 (rb3 - 1) fun g3 =>
                            let a3 := a2 + g3
                            if a6 ≤ a3 || hasBit u4 g3 then true
                            else
                              match addMark a3 m4 u4 with
                              | none => true
                              | some u5 =>
                                let m5 := a3 :: m4
                                allRange 1 (rb3 - g3) fun g6 =>
                                  if a6 ≤ g6 + a3 || hasBit u5 g6 then true
                                  else
                                    let a5 := a6 - g6
                                    if a5 - a3 < 3 then true
                                    else
                                      match addMark a5 m5 u5 with
                                      | none => true
                                      | some u6 =>
                                        let m6 := a5 :: m5
                                        allRange (a3 + 1) (a5 - 1) fun a4 =>
                                          if hasBit u6 (a4 - a3) || hasBit u6 (a5 - a4) then true
                                          else
                                            match addMark a4 m6 u6 with
                                            | none => true
                                            | some _ =>
                                              (L == 44) && (a1 == 1) && (a2 == 5) &&
                                              (a3 == 12) && (a4 == 25) && (a5 == 27) &&
                                              (a6 == 35) && (a7 == 41)

def checkAForLg1g8 (L g1 g8 : ℕ) : Bool :=
  let b2 := 6 * L - 231
  let s1 := g1 + g8
  if b2 < 3 * s1 + 2 then true
  else
    let rb2 := b2 - 3 * s1
    allRange 1 (rb2 - 1) (checkAForLg1g8g2 L g1 g8)

def checkAForLg1 (L g1 : ℕ) : Bool :=
  let b1 := 3 * L - 120
  allRange (g1 + 1) (b1 - g1) (checkAForLg1g8 L g1)

/-- Forbidden translated marks in Fact B (`[0, 45]`, corresponding to `rA ∪ {2}` shifted by `-1`). -/
def isForbB (x : ℕ) : Bool :=
  x == 1 || x == 2 || x == 3 || x == 7 || x == 14 ||
  x == 27 || x == 29 || x == 37 || x == 43

def checkBForG1g8 (g1 g8 : ℕ) : Bool :=
  let L := 45
  let b2 := 39
  let b3 := 99
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  if isForbB a1 then true
  else
    match addMark a1 m0 u0 with
    | none => true
    | some u1 =>
      if L ≤ g8 + a1 then true
      else
        let a7 := L - g8
        if isForbB a7 || a7 - a1 < 21 || hasBit u1 g8 then true
        else
          let m1 := a1 :: m0
          match addMark a7 m1 u1 with
          | none => true
          | some u2 =>
            let s1 := g1 + g8
            if b2 < 3 * s1 + 2 then true
            else
              let rb2 := b2 - 3 * s1
              let m2 := a7 :: m1
              allRange 1 (rb2 - 1) fun g2 =>
                let a2 := a1 + g2
                if a7 ≤ a2 || isForbB a2 || hasBit u2 g2 then true
                else
                  match addMark a2 m2 u2 with
                  | none => true
                  | some u3 =>
                    let m3 := a2 :: m2
                    allRange 1 (rb2 - g2) fun g7 =>
                      if a7 ≤ g7 + a2 || hasBit u3 g7 then true
                      else
                        let a6 := a7 - g7
                        if isForbB a6 || a6 - a2 < 10 then true
                        else
                          match addMark a6 m3 u3 with
                          | none => true
                          | some u4 =>
                            let s2 := g2 + g7
                            if b3 < 6 * s1 + 3 * s2 + 2 then true
                            else
                              let rb3 := b3 - 6 * s1 - 3 * s2
                              let m4 := a6 :: m3
                              allRange 1 (rb3 - 1) fun g3 =>
                                let a3 := a2 + g3
                                if a6 ≤ a3 || isForbB a3 || hasBit u4 g3 then true
                                else
                                  match addMark a3 m4 u4 with
                                  | none => true
                                  | some u5 =>
                                    let m5 := a3 :: m4
                                    allRange 1 (rb3 - g3) fun g6 =>
                                      if a6 ≤ g6 + a3 || hasBit u5 g6 then true
                                      else
                                        let a5 := a6 - g6
                                        if isForbB a5 || a5 - a3 < 3 then true
                                        else
                                          match addMark a5 m5 u5 with
                                          | none => true
                                          | some u6 =>
                                            let m6 := a5 :: m5
                                            allRange (a3 + 1) (a5 - 1) fun a4 =>
                                              if isForbB a4 || hasBit u6 (a4 - a3) ||
                                                 hasBit u6 (a5 - a4) then true
                                              else
                                                match addMark a4 m6 u6 with
                                                | none => true
                                                | some _ => false

def checkBForG1 (g1 : ℕ) : Bool :=
  allRange 1 (15 - g1) (checkBForG1g8 g1)

/-- Forbidden-mark predicates for the `(I = 1, J = 10)` refutation on `dgrA1 = [1, 58] \ {3, 56}`:
* `mode = 0`: no forbidden marks (`L ≤ 54`, certifying `H(1, 10) = 56`),
* `mode = 1`: `{1, 54}` forbidden (`a 0 = 2`, `L = 55`),
* `mode = 2`: `{2, 55}` forbidden (`a 0 = 1`, `L = 56` or `L = 57`). -/
@[inline] def isForb10 (mode x : ℕ) : Bool :=
  if mode == 1 then (x == 1 || x == 54)
  else if mode == 2 then (x == 2 || x == 55)
  else if 10 ≤ mode then (x + (mode - 10) == 2 || x + (mode - 10) == 3 || x + (mode - 10) == 59 || x + (mode - 10) == 60)
  else false

@[simp] lemma isForb10_zero (x : ℕ) : isForb10 0 x = false := rfl
@[simp] lemma isForb10_one (x : ℕ) : isForb10 1 x = (x == 1 || x == 54) := rfl
@[simp] lemma isForb10_two (x : ℕ) : isForb10 2 x = (x == 2 || x == 55) := rfl

/-- Inner step of the 10-mark outside-in checker for fixed `(mode, L, g1, g9, g2)`. -/
def check10ForLg1g9g2 (mode L g1 g9 g2 : ℕ) : Bool :=
  let b2 := 6 * L - 300
  let b3 := 10 * L - 465
  let b4 := 15 * L - 630
  let u0 := 2 ^ L
  let m0 := [0, L]
  let a1 := g1
  if isForb10 mode a1 then true
  else
    match addMark a1 m0 u0 with
    | none => true
    | some u1 =>
      if L ≤ g9 + a1 then true
      else
        let a8 := L - g9
        if isForb10 mode a8 || a8 - a1 < 31 || hasBit u1 g9 then true
        else
          let m1 := a1 :: m0
          match addMark a8 m1 u1 with
          | none => true
          | some u2 =>
            let s1 := g1 + g9
            if b2 < 3 * s1 + 2 then true
            else
              let rb2 := min (b2 - 3 * s1) (3 * (a8 - a1) - 91)
              if rb2 < 2 then true
              else
                let m2 := a8 :: m1
                let a2 := a1 + g2
                if a8 ≤ a2 || isForb10 mode a2 || hasBit u2 g2 then true
                else
                  match addMark a2 m2 u2 with
                  | none => true
                  | some u3 =>
                    let m3 := a2 :: m2
                    allRange 1 (rb2 - g2) fun g8 =>
                      if a8 ≤ g8 + a2 || hasBit u3 g8 then true
                      else
                        let a7 := a8 - g8
                        if isForb10 mode a7 || a7 - a2 < 15 then true
                        else
                          match addMark a7 m3 u3 with
                          | none => true
                          | some u4 =>
                            let s2 := g2 + g8
                            if b3 < 6 * s1 + 3 * s2 + 2 then true
                            else if 6 * (a8 - a1) < 171 + 3 * s2 + 2 then true
                            else
                              let rb3 := min (min (b3 - 6 * s1 - 3 * s2) (3 * (a7 - a2) - 45))
                                (6 * (a8 - a1) - 171 - 3 * s2)
                              if rb3 < 2 then true
                              else
                                let m4 := a7 :: m3
                                allRange 1 (rb3 - 1) fun g3 =>
                                  let a3 := a2 + g3
                                  if a7 ≤ a3 || isForb10 mode a3 || hasBit u4 g3 then true
                                  else
                                    match addMark a3 m4 u4 with
                                    | none => true
                                    | some u5 =>
                                      let m5 := a3 :: m4
                                      allRange 1 (rb3 - g3) fun g7 =>
                                        if a7 ≤ g7 + a3 || hasBit u5 g7 then true
                                        else
                                          let a6 := a7 - g7
                                          if isForb10 mode a6 || a6 - a3 < 6 then true
                                          else
                                            match addMark a6 m5 u5 with
                                            | none => true
                                            | some u6 =>
                                              let s3 := g3 + g7
                                              if b4 < 10 * s1 + 6 * s2 + 3 * s3 + 2 then true
                                              else if 10 * (a8 - a1) < 253 + 6 * s2 + 3 * s3 + 2 then true
                                              else if 6 * (a7 - a2) < 78 + 3 * s3 + 2 then true
                                              else
                                                let rb4 := min
                                                  (min (b4 - 10 * s1 - 6 * s2 - 3 * s3)
                                                    (10 * (a8 - a1) - 253 - 6 * s2 - 3 * s3))
                                                  (6 * (a7 - a2) - 78 - 3 * s3)
                                                if rb4 < 2 then true
                                                else
                                                  let m6 := a6 :: m5
                                                  allRange 1 (rb4 - 1) fun g4 =>
                                                    let a4 := a3 + g4
                                                    if a6 ≤ a4 || isForb10 mode a4 ||
                                                       hasBit u6 g4 then true
                                                    else
                                                      match addMark a4 m6 u6 with
                                                      | none => true
                                                      | some u7 =>
                                                        let m7 := a4 :: m6
                                                        allRange 1 (rb4 - g4) fun g6 =>
                                                          if a6 ≤ g6 + a4 || hasBit u7 g6 then true
                                                          else
                                                            let a5 := a6 - g6
                                                            if isForb10 mode a5 ||
                                                               hasBit u7 (a5 - a4) then true
                                                            else
                                                              match addMark a5 m7 u7 with
                                                              | none => true
                                                              | some _ => false

def check10ForLg1g9 (mode L g1 g9 : ℕ) : Bool :=
  let b2 := 6 * L - 300
  let s1 := g1 + g9
  if L ≤ g9 + g1 then true
  else
    let a8 := L - g9
    if b2 < 3 * s1 + 2 then true
    else
      let rb2 := min (b2 - 3 * s1) (3 * (a8 - g1) - 91)
      if rb2 < 2 then true
      else allRange 1 (rb2 - 1) (check10ForLg1g9g2 mode L g1 g9)

end DisjointGolombRulersRefutation.Core
end

section
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/


/-! Reused outside-in 10-mark checker soundness; no certificate assumptions. -/


namespace DisjointGolombRulersRefutation

open Finset
open DisjointGolombRulersRefutation.Core

private lemma dgr10_not_le_sub_add {x y z : ℕ} (h1 : x < y) (h2 : y < z) :
    ¬ (z ≤ z - y + x) := by omega

private lemma dgr10_not_lt_add3 {A B C x y : ℕ} (h : B + C + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C + 2) := by omega

private lemma dgr10_not_lt_add3' {A B C x y : ℕ} (h : B + C + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A < B + C + 2) := by omega

private lemma dgr10_not_lt_add4 {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C1 + C2 + 2) := by omega

private lemma dgr10_not_lt_add4' {A B C1 C2 x y : ℕ} (h : B + C1 + C2 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A < B + C1 + C2 + 2) := by omega

private lemma dgr10_not_lt_add5 {A B C1 C2 C3 x y : ℕ} (h : B + C1 + C2 + C3 + (x + y) ≤ A)
    (hx : 1 ≤ x) (hy : 1 ≤ y) : ¬ (A - B < C1 + C2 + C3 + 2) := by omega

private lemma dgr10_le_sub2 {A B D : ℕ} (h : B + D ≤ A) : D ≤ A - B := by omega

private lemma dgr10_le_sub3 {A B C D : ℕ} (h : B + C + D ≤ A) : D ≤ A - B - C := by omega

private lemma dgr10_le_sub4 {A B C1 C2 D : ℕ} (h : B + C1 + C2 + D ≤ A) :
    D ≤ A - B - C1 - C2 := by omega

private lemma dgr10_le_sub5 {A B C1 C2 C3 D : ℕ} (h : B + C1 + C2 + C3 + D ≤ A) :
    D ≤ A - B - C1 - C2 - C3 := by omega

/-- Generic soundness of `check10ForLg1g9g2`: if the outside-in checker returns `true` for
`(mode, a 9, a 1, a 9 - a 8, a 2 - a 1)`, then no strictly increasing 10-mark Sidon sequence
avoiding `isForb10 mode` with `a 0 = 0` exists. -/
lemma fact10_seq {mode : ℕ} {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0)
    (hforb : ∀ i : Fin 10, isForb10 mode (a i) = false)
    (hchk : check10ForLg1g9g2 mode (a 9) (a 1) (a 9 - a 8) (a 2 - a 1) = true) :
    False := by
  have h01 : a 0 < a 1 := hmono (by decide)
  have h12 : a 1 < a 2 := hmono (by decide)
  have h23 : a 2 < a 3 := hmono (by decide)
  have h34 : a 3 < a 4 := hmono (by decide)
  have h45 : a 4 < a 5 := hmono (by decide)
  have h56 : a 5 < a 6 := hmono (by decide)
  have h67 : a 6 < a 7 := hmono (by decide)
  have h78 : a 7 < a 8 := hmono (by decide)
  have h89 : a 8 < a 9 := hmono (by decide)
  obtain ⟨hb81, hb72, hb63, -, -, hlin2, hlin3, hlin4,
    hin8_12, hin8_123, hin8_1234, hin6_12, hin6_123⟩ := sidon10_linear_bounds hmono hS ha0
  rw [ha0, Nat.sub_zero] at hlin2 hlin3 hlin4
  set L := a 9
  have hLpos : 0 < L := lt_trans (ha0 ▸ h01) (hmono (by decide : (1 : Fin 10) < 9))
  have h2_if1 : ¬ (L ≤ L - a 8 + a 1) :=
    dgr10_not_le_sub_add (hmono (by decide : (1 : Fin 10) < 8)) h89
  have ha8_eq : L - (L - a 8) = a 8 := Nat.sub_sub_self (le_of_lt h89)
  have h81_notlt : ¬ (a 8 - a 1 < 31) := Nat.not_lt.mpr hb81
  have hg2_lo : 1 ≤ a 2 - a 1 := Nat.sub_pos_of_lt h12
  have hg8_lo : 1 ≤ a 8 - a 7 := Nat.sub_pos_of_lt h78
  have h2_if3 : ¬ (6 * L - 300 < 3 * (a 1 + (L - a 8)) + 2) :=
    dgr10_not_lt_add3 hlin2 hg2_lo hg8_lo
  have hrb2_ge : (a 2 - a 1) + (a 8 - a 7) ≤
      min (6 * L - 300 - 3 * (a 1 + (L - a 8))) (3 * (a 8 - a 1) - 91) :=
    le_min (dgr10_le_sub3 hlin2) (dgr10_le_sub2 hin8_12)
  have h2_if4 : ¬ (min (6 * L - 300 - 3 * (a 1 + (L - a 8))) (3 * (a 8 - a 1) - 91) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg2_lo hg8_lo) hrb2_ge)
  have ha2_eq : a 1 + (a 2 - a 1) = a 2 := Nat.add_sub_of_le (le_of_lt h12)
  have h82_notle : ¬ (a 8 ≤ a 2) := Nat.not_le.mpr (hmono (by decide : (2 : Fin 10) < 8))
  have ha7_eq : a 8 - (a 8 - a 7) = a 7 := Nat.sub_sub_self (le_of_lt h78)
  have h4_if1_lt : ¬ (a 8 ≤ a 8 - a 7 + a 2) :=
    dgr10_not_le_sub_add (hmono (by decide : (2 : Fin 10) < 7)) h78
  have h72_notlt : ¬ (a 7 - a 2 < 15) := Nat.not_lt.mpr hb72
  have hg3_lo : 1 ≤ a 3 - a 2 := Nat.sub_pos_of_lt h23
  have hg7_lo : 1 ≤ a 7 - a 6 := Nat.sub_pos_of_lt h67
  have h4_if3 :
      ¬ (10 * L - 465 < 6 * (a 1 + (L - a 8)) + 3 * ((a 2 - a 1) + (a 8 - a 7)) + 2) :=
    dgr10_not_lt_add4 hlin3 hg3_lo hg7_lo
  have h4_if4 :
      ¬ (6 * (a 8 - a 1) < 171 + 3 * ((a 2 - a 1) + (a 8 - a 7)) + 2) :=
    dgr10_not_lt_add3' hin8_123 hg3_lo hg7_lo
  have hrb3_ge : (a 3 - a 2) + (a 7 - a 6) ≤
      min (min (10 * L - 465 - 6 * (a 1 + (L - a 8)) - 3 * ((a 2 - a 1) + (a 8 - a 7)))
          (3 * (a 7 - a 2) - 45))
        (6 * (a 8 - a 1) - 171 - 3 * ((a 2 - a 1) + (a 8 - a 7))) :=
    le_min (le_min (dgr10_le_sub4 hlin3) (dgr10_le_sub2 hin6_12)) (dgr10_le_sub3 hin8_123)
  have h4_if5 :
      ¬ (min (min (10 * L - 465 - 6 * (a 1 + (L - a 8)) - 3 * ((a 2 - a 1) + (a 8 - a 7)))
          (3 * (a 7 - a 2) - 45))
        (6 * (a 8 - a 1) - 171 - 3 * ((a 2 - a 1) + (a 8 - a 7))) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg3_lo hg7_lo) hrb3_ge)
  have hg3_hi : (a 3 - a 2) + 1 ≤ (a 3 - a 2) + (a 7 - a 6) := Nat.add_le_add_left hg7_lo _
  have ha3_eq : a 2 + (a 3 - a 2) = a 3 := Nat.add_sub_of_le (le_of_lt h23)
  have h73_notle : ¬ (a 7 ≤ a 3) := Nat.not_le.mpr (hmono (by decide : (3 : Fin 10) < 7))
  have ha6_eq : a 7 - (a 7 - a 6) = a 6 := Nat.sub_sub_self (le_of_lt h67)
  have h6_if1_lt : ¬ (a 7 ≤ a 7 - a 6 + a 3) :=
    dgr10_not_le_sub_add (hmono (by decide : (3 : Fin 10) < 6)) h67
  have h63_notlt : ¬ (a 6 - a 3 < 6) := Nat.not_lt.mpr hb63
  have hg4_lo : 1 ≤ a 4 - a 3 := Nat.sub_pos_of_lt h34
  have hg6_lo : 1 ≤ a 6 - a 5 := Nat.sub_pos_of_lt h56
  have h6_if3 :
      ¬ (15 * L - 630 < 10 * (a 1 + (L - a 8)) + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
          3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add5 hlin4 hg4_lo hg6_lo
  have h6_if4 :
      ¬ (10 * (a 8 - a 1) < 253 + 6 * ((a 2 - a 1) + (a 8 - a 7)) +
          3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add4' hin8_1234 hg4_lo hg6_lo
  have h6_if5 :
      ¬ (6 * (a 7 - a 2) < 78 + 3 * ((a 3 - a 2) + (a 7 - a 6)) + 2) :=
    dgr10_not_lt_add3' hin6_123 hg4_lo hg6_lo
  have hrb4_ge : (a 4 - a 3) + (a 6 - a 5) ≤
      min (min (15 * L - 630 - 10 * (a 1 + (L - a 8)) - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6)))
            (10 * (a 8 - a 1) - 253 - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6))))
          (6 * (a 7 - a 2) - 78 - 3 * ((a 3 - a 2) + (a 7 - a 6))) :=
    le_min (le_min (dgr10_le_sub5 hlin4) (dgr10_le_sub4 hin8_1234)) (dgr10_le_sub3 hin6_123)
  have h6_if6 :
      ¬ (min (min (15 * L - 630 - 10 * (a 1 + (L - a 8)) - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6)))
            (10 * (a 8 - a 1) - 253 - 6 * ((a 2 - a 1) + (a 8 - a 7)) -
              3 * ((a 3 - a 2) + (a 7 - a 6))))
          (6 * (a 7 - a 2) - 78 - 3 * ((a 3 - a 2) + (a 7 - a 6))) < 2) :=
    Nat.not_lt.mpr (le_trans (Nat.add_le_add hg4_lo hg6_lo) hrb4_ge)
  have hg4_hi : (a 4 - a 3) + 1 ≤ (a 4 - a 3) + (a 6 - a 5) := Nat.add_le_add_left hg6_lo _
  have ha4_eq : a 3 + (a 4 - a 3) = a 4 := Nat.add_sub_of_le (le_of_lt h34)
  have h64_notle : ¬ (a 6 ≤ a 4) := Nat.not_le.mpr (hmono (by decide : (4 : Fin 10) < 6))
  have ha5_eq : a 6 - (a 6 - a 5) = a 5 := Nat.sub_sub_self (le_of_lt h56)
  have h8_if1_lt : ¬ (a 6 ≤ a 6 - a 5 + a 4) :=
    dgr10_not_le_sub_add (hmono (by decide : (4 : Fin 10) < 5)) h56
  -- Distinctness and list-membership facts (all proved cleanly before unfolding `hchk`).
  have hne89 : a 8 ≠ a 9 := ne_of_lt h89
  have hne21 : a 2 ≠ a 1 := ne_of_gt h12
  have hne78 : a 7 ≠ a 8 := ne_of_lt h78
  have hne32 : a 3 ≠ a 2 := ne_of_gt h23
  have hne67 : a 6 ≠ a 7 := ne_of_lt h67
  have hne43 : a 4 ≠ a 3 := ne_of_gt h34
  have hne56 : a 5 ≠ a 6 := ne_of_lt h56
  have hne54 : a 5 ≠ a 4 := ne_of_gt h45
  have hne_ij : ∀ {i j : Fin 10}, i ≠ j → a i ≠ a j := fun hij h => hij (hmono.injective h)
  have hm0_nd : ([0, L] : List ℕ).Nodup := by
    simp [ne_of_lt hLpos]
  have ha1_not : a 1 ∉ ([0, L] : List ℕ) := by
    simp [L, ← ha0, hne_ij (by decide : (1 : Fin 10) ≠ 0), hne_ij (by decide : (1 : Fin 10) ≠ 9)]
  have hm1_nd : (a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha1_not, hm0_nd⟩
  have ha8_not : a 8 ∉ a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (8 : Fin 10) ≠ 1), hne_ij (by decide : (8 : Fin 10) ≠ 0),
      hne_ij (by decide : (8 : Fin 10) ≠ 9)]
  have hm2_nd : (a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha8_not, hm1_nd⟩
  have ha2_not : a 2 ∉ a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (2 : Fin 10) ≠ 8), hne_ij (by decide : (2 : Fin 10) ≠ 1),
      hne_ij (by decide : (2 : Fin 10) ≠ 0), hne_ij (by decide : (2 : Fin 10) ≠ 9)]
  have hm3_nd : (a 2 :: a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha2_not, hm2_nd⟩
  have ha7_not : a 7 ∉ a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (7 : Fin 10) ≠ 2), hne_ij (by decide : (7 : Fin 10) ≠ 8),
      hne_ij (by decide : (7 : Fin 10) ≠ 1), hne_ij (by decide : (7 : Fin 10) ≠ 0),
      hne_ij (by decide : (7 : Fin 10) ≠ 9)]
  have hm4_nd : (a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup := List.nodup_cons.2 ⟨ha7_not, hm3_nd⟩
  have ha3_not : a 3 ∉ a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (3 : Fin 10) ≠ 7), hne_ij (by decide : (3 : Fin 10) ≠ 2),
      hne_ij (by decide : (3 : Fin 10) ≠ 8), hne_ij (by decide : (3 : Fin 10) ≠ 1),
      hne_ij (by decide : (3 : Fin 10) ≠ 0), hne_ij (by decide : (3 : Fin 10) ≠ 9)]
  have hm5_nd : (a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha3_not, hm4_nd⟩
  have ha6_not : a 6 ∉ a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (6 : Fin 10) ≠ 3), hne_ij (by decide : (6 : Fin 10) ≠ 7),
      hne_ij (by decide : (6 : Fin 10) ≠ 2), hne_ij (by decide : (6 : Fin 10) ≠ 8),
      hne_ij (by decide : (6 : Fin 10) ≠ 1), hne_ij (by decide : (6 : Fin 10) ≠ 0),
      hne_ij (by decide : (6 : Fin 10) ≠ 9)]
  have hm6_nd : (a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha6_not, hm5_nd⟩
  have ha4_not : a 4 ∉ a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (4 : Fin 10) ≠ 6), hne_ij (by decide : (4 : Fin 10) ≠ 3),
      hne_ij (by decide : (4 : Fin 10) ≠ 7), hne_ij (by decide : (4 : Fin 10) ≠ 2),
      hne_ij (by decide : (4 : Fin 10) ≠ 8), hne_ij (by decide : (4 : Fin 10) ≠ 1),
      hne_ij (by decide : (4 : Fin 10) ≠ 0), hne_ij (by decide : (4 : Fin 10) ≠ 9)]
  have hm7_nd : (a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L]).Nodup :=
    List.nodup_cons.2 ⟨ha4_not, hm6_nd⟩
  have ha5_not : a 5 ∉ a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L] := by
    simp [L, ← ha0, hne_ij (by decide : (5 : Fin 10) ≠ 4), hne_ij (by decide : (5 : Fin 10) ≠ 6),
      hne_ij (by decide : (5 : Fin 10) ≠ 3), hne_ij (by decide : (5 : Fin 10) ≠ 7),
      hne_ij (by decide : (5 : Fin 10) ≠ 2), hne_ij (by decide : (5 : Fin 10) ≠ 8),
      hne_ij (by decide : (5 : Fin 10) ≠ 1), hne_ij (by decide : (5 : Fin 10) ≠ 0),
      hne_ij (by decide : (5 : Fin 10) ≠ 9)]
  have hm0_sub : ∀ m ∈ ([0, L] : List ℕ), m ∈ Set.range a := by
    intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨0, ha0⟩
    · exact ⟨9, rfl⟩
  have hm1_sub : ∀ m ∈ a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨1, rfl⟩; exact hm0_sub m hm
  have hm2_sub : ∀ m ∈ a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨8, rfl⟩; exact hm1_sub m hm
  have hm3_sub : ∀ m ∈ a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨2, rfl⟩; exact hm2_sub m hm
  have hm4_sub : ∀ m ∈ a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨7, rfl⟩; exact hm3_sub m hm
  have hm5_sub : ∀ m ∈ a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨3, rfl⟩; exact hm4_sub m hm
  have hm6_sub : ∀ m ∈ a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨6, rfl⟩; exact hm5_sub m hm
  have hm7_sub : ∀ m ∈ a 4 :: a 6 :: a 3 :: a 7 :: a 2 :: a 8 :: a 1 :: [0, L], m ∈ Set.range a := by
    intro m hm; rcases List.mem_cons.1 hm with rfl | hm; exact ⟨4, rfl⟩; exact hm6_sub m hm
  -- Now walk through `check10ForLg1g9g2` with ZERO `omega` calls.
  have hu0 : MaskExact [0, L] (2 ^ L) := maskExact_pair hLpos
  unfold check10ForLg1g9g2 at hchk
  dsimp only at hchk
  simp only [hforb 1, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨u1, hadd1, hu1⟩ := addMark_sound hS hm0_nd hm0_sub ⟨1, rfl⟩ ha1_not hu0
  rw [hadd1] at hchk
  dsimp only at hchk
  have hb_g9 : hasBit u1 (L - a 8) = false := by
    have h := hasBit_false_of_fresh hS hm1_sub hu1 ⟨8, rfl⟩ ⟨9, rfl⟩ hne89 ha8_not
    rwa [absDiff_eq_sub h89.le] at h
  have h2_if2 : (isForb10 mode (a 8) || a 8 - a 1 < 31 || hasBit u1 (L - a 8)) = false := by
    rw [hforb 8, hb_g9, Bool.false_or, Bool.or_false]; exact decide_eq_false h81_notlt
  simp only [h2_if1, ↓reduceIte, ha8_eq, h2_if2, Bool.false_eq_true] at hchk
  obtain ⟨u2, hadd2, hu2⟩ := addMark_sound hS hm1_nd hm1_sub ⟨8, rfl⟩ ha8_not hu1
  rw [hadd2] at hchk
  dsimp only at hchk
  simp only [h2_if3, h2_if4, ↓reduceIte] at hchk
  have hb_g2 : hasBit u2 (a 2 - a 1) = false := by
    have h := hasBit_false_of_fresh hS hm2_sub hu2 ⟨2, rfl⟩ ⟨1, rfl⟩ hne21 ha2_not
    rwa [absDiff_comm, absDiff_eq_sub h12.le] at h
  have h3_if : (a 8 ≤ a 2 || isForb10 mode (a 2) || hasBit u2 (a 2 - a 1)) = false := by
    rw [hforb 2, hb_g2, Bool.or_false, Bool.or_false]; exact decide_eq_false h82_notle
  simp only [ha2_eq, h3_if, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨u3, hadd3, hu3⟩ := addMark_sound hS hm2_nd hm2_sub ⟨2, rfl⟩ ha2_not hu2
  rw [hadd3] at hchk
  dsimp only at hchk
  -- Step 4: g8 = a 8 - a 7
  have h4 := allRange_eq_true hchk (x := a 8 - a 7) hg8_lo (Nat.le_sub_of_add_le' hrb2_ge)
  have hb_g8 : hasBit u3 (a 8 - a 7) = false := by
    have h := hasBit_false_of_fresh hS hm3_sub hu3 ⟨7, rfl⟩ ⟨8, rfl⟩ hne78 ha7_not
    rwa [absDiff_eq_sub h78.le] at h
  have h4_if1 : (a 8 ≤ a 8 - a 7 + a 2 || hasBit u3 (a 8 - a 7)) = false := by
    rw [hb_g8, Bool.or_false]; exact decide_eq_false h4_if1_lt
  have h4_if2 : (isForb10 mode (a 7) || a 7 - a 2 < 15) = false := by
    rw [hforb 7, Bool.false_or]; exact decide_eq_false h72_notlt
  simp only [h4_if1, Bool.false_eq_true, ↓reduceIte, ha7_eq, h4_if2] at h4
  obtain ⟨u4, hadd4, hu4⟩ := addMark_sound hS hm3_nd hm3_sub ⟨7, rfl⟩ ha7_not hu3
  rw [hadd4] at h4
  dsimp only at h4
  simp only [h4_if3, h4_if4, h4_if5, ↓reduceIte] at h4
  -- Step 5: g3 = a 3 - a 2
  have h5 := allRange_eq_true h4 (x := a 3 - a 2) hg3_lo
    (Nat.le_sub_of_add_le (le_trans hg3_hi hrb3_ge))
  have hb_g3 : hasBit u4 (a 3 - a 2) = false := by
    have h := hasBit_false_of_fresh hS hm4_sub hu4 ⟨3, rfl⟩ ⟨2, rfl⟩ hne32 ha3_not
    rwa [absDiff_comm, absDiff_eq_sub h23.le] at h
  have h5_if : (a 7 ≤ a 3 || isForb10 mode (a 3) || hasBit u4 (a 3 - a 2)) = false := by
    rw [hforb 3, hb_g3, Bool.or_false, Bool.or_false]; exact decide_eq_false h73_notle
  simp only [ha3_eq, h5_if, Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨u5, hadd5, hu5⟩ := addMark_sound hS hm4_nd hm4_sub ⟨3, rfl⟩ ha3_not hu4
  rw [hadd5] at h5
  dsimp only at h5
  -- Step 6: g7 = a 7 - a 6
  have h6 := allRange_eq_true h5 (x := a 7 - a 6) hg7_lo (Nat.le_sub_of_add_le' hrb3_ge)
  have hb_g7 : hasBit u5 (a 7 - a 6) = false := by
    have h := hasBit_false_of_fresh hS hm5_sub hu5 ⟨6, rfl⟩ ⟨7, rfl⟩ hne67 ha6_not
    rwa [absDiff_eq_sub h67.le] at h
  have h6_if1 : (a 7 ≤ a 7 - a 6 + a 3 || hasBit u5 (a 7 - a 6)) = false := by
    rw [hb_g7, Bool.or_false]; exact decide_eq_false h6_if1_lt
  have h6_if2 : (isForb10 mode (a 6) || a 6 - a 3 < 6) = false := by
    rw [hforb 6, Bool.false_or]; exact decide_eq_false h63_notlt
  simp only [h6_if1, Bool.false_eq_true, ↓reduceIte, ha6_eq, h6_if2] at h6
  obtain ⟨u6, hadd6, hu6⟩ := addMark_sound hS hm5_nd hm5_sub ⟨6, rfl⟩ ha6_not hu5
  rw [hadd6] at h6
  dsimp only at h6
  simp only [h6_if3, h6_if4, h6_if5, h6_if6, ↓reduceIte] at h6
  -- Step 7: g4 = a 4 - a 3
  have h7 := allRange_eq_true h6 (x := a 4 - a 3) hg4_lo
    (Nat.le_sub_of_add_le (le_trans hg4_hi hrb4_ge))
  have hb_g4 : hasBit u6 (a 4 - a 3) = false := by
    have h := hasBit_false_of_fresh hS hm6_sub hu6 ⟨4, rfl⟩ ⟨3, rfl⟩ hne43 ha4_not
    rwa [absDiff_comm, absDiff_eq_sub h34.le] at h
  have h7_if : (a 6 ≤ a 4 || isForb10 mode (a 4) || hasBit u6 (a 4 - a 3)) = false := by
    rw [hforb 4, hb_g4, Bool.or_false, Bool.or_false]; exact decide_eq_false h64_notle
  simp only [ha4_eq, h7_if, Bool.false_eq_true, ↓reduceIte] at h7
  obtain ⟨u7, hadd7, hu7⟩ := addMark_sound hS hm6_nd hm6_sub ⟨4, rfl⟩ ha4_not hu6
  rw [hadd7] at h7
  dsimp only at h7
  -- Step 8: g6 = a 6 - a 5
  have h8 := allRange_eq_true h7 (x := a 6 - a 5) hg6_lo (Nat.le_sub_of_add_le' hrb4_ge)
  have hb_g6 : hasBit u7 (a 6 - a 5) = false := by
    have h := hasBit_false_of_fresh hS hm7_sub hu7 ⟨5, rfl⟩ ⟨6, rfl⟩ hne56 ha5_not
    rwa [absDiff_eq_sub h56.le] at h
  have h8_if1 : (a 6 ≤ a 6 - a 5 + a 4 || hasBit u7 (a 6 - a 5)) = false := by
    rw [hb_g6, Bool.or_false]; exact decide_eq_false h8_if1_lt
  have hb_g5 : hasBit u7 (a 5 - a 4) = false := by
    have h := hasBit_false_of_fresh hS hm7_sub hu7 ⟨5, rfl⟩ ⟨4, rfl⟩ hne54 ha5_not
    rwa [absDiff_comm, absDiff_eq_sub h45.le] at h
  have h8_if2 : (isForb10 mode (a 5) || hasBit u7 (a 5 - a 4)) = false := by
    rw [hforb 5, hb_g5, Bool.false_or]
  simp only [h8_if1, Bool.false_eq_true, ↓reduceIte, ha5_eq, h8_if2] at h8
  obtain ⟨u8, hadd8, -⟩ := addMark_sound hS hm7_nd hm7_sub ⟨5, rfl⟩ ha5_not hu7
  rw [hadd8] at h8
  exact Bool.false_ne_true h8


end DisjointGolombRulersRefutation
end

section
/- Copyright (c) 2026 Tyler B. Hughes. Reused under Apache-2.0. -/
namespace DisjointGolombRulersRefutation
open Finset Core
/-- Reflection of a 10-mark sequence `a` with `a 0 = 0`. -/
def reflect10 (a : Fin 10 → ℕ) (i : Fin 10) : ℕ := a 9 - a i.rev

/-- Helper: reflection of a strictly increasing 10-mark Sidon sequence `a` with `a 0 = 0`
gives a strictly increasing 10-mark Sidon sequence `reflect10 a` with `reflect10 a 0 = 0`,
`reflect10 a 9 = a 9`, and swapped outer gaps `reflect10 a 1 = a 9 - a 8`,
`reflect10 a 9 - reflect10 a 8 = a 1`. -/
lemma sidon10_reflect_seq {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) :
    StrictMono (reflect10 a) ∧ IsSidon (Set.range (reflect10 a)) ∧
      reflect10 a 0 = 0 ∧ reflect10 a 9 = a 9 ∧
      reflect10 a 1 = a 9 - a 8 ∧ reflect10 a 9 - reflect10 a 8 = a 1 := by
  have hc_mono : StrictMono (reflect10 a) := fun i j hij => by
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.2 hij
    have h1 := hmono hrev
    have h2 := hmono.monotone (show i.rev ≤ 9 by omega)
    dsimp only [reflect10]
    omega
  have hc_range : Set.range (reflect10 a) = (fun x => a 9 - x) '' Set.range a := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a i.rev, ⟨i.rev, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i.rev, by simp [reflect10]⟩
  have hc_sidon : IsSidon (Set.range (reflect10 a)) := by
    rw [hc_range]
    refine isSidon_reflect hS ?_
    rintro _ ⟨i, rfl⟩
    exact hmono.monotone (show i ≤ 9 by omega)
  have hc0 : reflect10 a 0 = 0 := by simp [reflect10]
  have hc9 : reflect10 a 9 = a 9 := by simp [reflect10, ha0]
  have hc1 : reflect10 a 1 = a 9 - a 8 := rfl
  have hc98 : reflect10 a 9 - reflect10 a 8 = a 1 := by
    have h8 : reflect10 a 8 = a 9 - a 1 := rfl
    have h19 := hmono (show (1 : Fin 10) < 9 by decide)
    omega
  exact ⟨hc_mono, hc_sidon, hc0, hc9, hc1, hc98⟩

/-- In any 10-mark Sidon sequence with `a 0 = 0`, the two outer gaps `a 1` and `a 9 - a 8`
are distinct. -/
lemma sidon10_outer_gaps_ne {a : Fin 10 → ℕ} (hmono : StrictMono a)
    (hS : IsSidon (Set.range a)) (ha0 : a 0 = 0) : a 1 ≠ a 9 - a 8 := by
  intro heq
  have h89 := hmono (show (8 : Fin 10) < 9 by decide)
  have h01 := hmono (show (0 : Fin 10) < 1 by decide)
  have h18 := hmono (show (1 : Fin 10) < 8 by decide)
  have hsum : a 1 + a 8 = a 0 + a 9 := by omega
  rcases hS (a 1) ⟨1, rfl⟩ (a 0) ⟨0, rfl⟩ (a 8) ⟨8, rfl⟩ (a 9) ⟨9, rfl⟩ hsum with
    ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega


end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def checkPair (mode L : ℕ) : Bool :=
  allRange 1 (2 * L - 102) fun g1 =>
    allRange 1 (2 * L - 101 - g1) fun g9 =>
      check10ForLg1g9 mode L g1 g9

end DisjointGolombRulersRefutation
end

section
namespace DisjointGolombRulersRefutation
open Finset Core
set_option maxHeartbeats 2000000

def witness57 : Finset ℕ := ((((Icc 1 61).erase 2).erase 3).erase 59).erase 60
theorem witness57_card : witness57.card = 57 := by decide +kernel

lemma witness57_mem {x : ℕ} (h : x ∈ witness57) :
    1 ≤ x ∧ x ≤ 61 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 59 ∧ x ≠ 60 := by
  simp only [witness57, mem_erase, mem_Icc] at h
  tauto

lemma packet_reject {mode : ℕ} {a : Fin 10 → ℕ}
    (hm : StrictMono a) (hs : IsSidon (Set.range a)) (ha : a 0 = 0)
    (hf : ∀ i, isForb10 mode (a i) = false)
    (hc : checkPair mode (a 9) = true) : False := by
  have h01 := hm (show (0 : Fin 10) < 1 by decide)
  have h12 := hm (show (1 : Fin 10) < 2 by decide)
  have h18 := hm (show (1 : Fin 10) < 8 by decide)
  have h78 := hm (show (7 : Fin 10) < 8 by decide)
  have h89 := hm (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, _, _, hlin, _, _, hin, _, _, _, _⟩ := sidon10_linear_bounds hm hs ha
  rw [ha, Nat.sub_zero] at hlin
  have c1 := allRange_eq_true hc (x := a 1) (by omega) (by omega)
  have c2 := allRange_eq_true c1 (x := a 9 - a 8) (by omega) (by omega)
  unfold check10ForLg1g9 at c2
  have hlt : ¬ a 9 ≤ a 9 - a 8 + a 1 := by omega
  have hh : ¬ 6 * a 9 - 300 < 3 * (a 1 + (a 9 - a 8)) + 2 := by omega
  have he : a 9 - (a 9 - a 8) = a 8 := by omega
  have hr : 2 ≤ min (6 * a 9 - 300 - 3 * (a 1 + (a 9 - a 8))) (3 * (a 8 - a 1) - 91) := by
    exact le_min (by omega) (by omega)
  simp only [hlt, ↓reduceIte, hh, he, not_lt.mpr hr] at c2
  exact fact10_seq hm hs ha hf (allRange_eq_true c2 (by omega) (by omega))

attribute [local irreducible] checkPair
lemma checkPair_transport {m n L K : ℕ} (hm : m = n) (hL : L = K)
    (h : checkPair n K = true) : checkPair m L = true := by
  subst m; subst L; exact h

lemma large_endpoints (m t L : ℕ)
    (hm : 1 ≤ m ∧ m ≤ 61 ∧ m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 59 ∧ m ≠ 60)
    (ht : 1 ≤ t ∧ t ≤ 61 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 59 ∧ t ≠ 60)
    (hL : L = t - m) (hgt : ¬ L ≤ 54) :
    (m = 1 ∧ L = 55) ∨ (m = 6 ∧ L = 55) ∨
      (m = 1 ∧ L = 56) ∨ (m = 5 ∧ L = 56) ∨
      (m = 1 ∧ L = 57) ∨ (m = 4 ∧ L = 57) ∨
      (m = 1 ∧ L = 60) := by omega

lemma forbid57 (m x : ℕ) (hg : m ≤ x)
    (hx : 1 ≤ x ∧ x ≤ 61 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 59 ∧ x ≠ 60) :
    isForb10 (10 + m) (x - m) = false := by
  have h1 : (10 + m == 1) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  have h2 : (10 + m == 2) = false := by
    apply beq_eq_false_iff_ne.mpr
    omega
  have h3 : 10 ≤ 10 + m := by omega
  have h4 : x - m + (10 + m - 10) = x := by omega
  simp only [isForb10, h1, h2, Bool.false_eq_true, ↓reduceIte, h3, h4,
    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2.1⟩, hx.2.2.2.2.2⟩

theorem not_hasDGRIn_witness57
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true) (cert655 : checkPair 16 55 = true)
    (cert156 : checkPair 11 56 = true) (cert556 : checkPair 15 56 = true)
    (cert157 : checkPair 11 57 = true) (cert457 : checkPair 14 57 = true)
    (cert160 : checkPair 11 60 = true) : ¬ HasDGRIn 1 10 witness57 := by
  rintro ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hs⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ 61 ∧ e i ≠ 2 ∧ e i ≠ 3 ∧ e i ≠ 59 ∧ e i ≠ 60 :=
    fun i => witness57_mem (hsub (orderEmbOfFin_mem r hcard i))
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hs ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  have h0 := he_mem 0
  have h9 := he_mem 9
  have hb9b : b 9 = e 9 - e 0 := rfl
  have hb9_hi : b 9 ≤ 60 := by omega
  have h01 := hb_mono (show (0 : Fin 10) < 1 by decide)
  have h12 := hb_mono (show (1 : Fin 10) < 2 by decide)
  have h78 := hb_mono (show (7 : Fin 10) < 8 by decide)
  have h89 := hb_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, hs1, _, hlin, _, _, _, _, _, _, _⟩ := sidon10_linear_bounds hb_mono hb_sidon hb0
  have hlo : 52 ≤ b 9 := by omega
  by_cases hle : b 9 ≤ 54
  · apply packet_reject hb_mono hb_sidon hb0 (mode := 0) (fun _ => rfl)
    have hcases : b 9 = 52 ∨ b 9 = 53 ∨ b 9 = 54 := by omega
    rcases hcases with h | h | h
    · exact checkPair_transport rfl h cert52
    · exact checkPair_transport rfl h cert53
    · exact checkPair_transport rfl h cert54
  · have hf : ∀ i, isForb10 (10 + e 0) (b i) = false :=
      fun i => forbid57 (e 0) (e i) (he_ge0 i) (he_mem i)
    apply packet_reject hb_mono hb_sidon hb0 hf
    have hcases := large_endpoints (e 0) (e 9) (b 9) h0 h9 hb9b hle
    rcases hcases with h | h | h | h | h | h | h
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert155
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert655
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert156
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert556
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert157
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert457
    · exact checkPair_transport (congrArg (10 + ·) h.1) h.2 cert160

end DisjointGolombRulersRefutation
end

section
namespace DisjointGolombRulersRefutation
open Finset Core
set_option maxHeartbeats 2000000
attribute [local irreducible] checkPair
theorem not_hasDGRIn_witness57_mirror
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true)
    (cert156 : checkPair 11 56 = true)
    (cert157 : checkPair 11 57 = true)
    (cert160 : checkPair 11 60 = true) : ¬ HasDGRIn 1 10 witness57 := by
  rintro ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hs⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ 61 ∧ e i ≠ 2 ∧ e i ≠ 3 ∧ e i ≠ 59 ∧ e i ≠ 60 :=
    fun i => witness57_mem (hsub (orderEmbOfFin_mem r hcard i))
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hs ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  have h0 := he_mem 0
  have h9 := he_mem 9
  have hb9b : b 9 = e 9 - e 0 := rfl
  have hb9_hi : b 9 ≤ 60 := by omega
  have h01 := hb_mono (show (0 : Fin 10) < 1 by decide)
  have h12 := hb_mono (show (1 : Fin 10) < 2 by decide)
  have h78 := hb_mono (show (7 : Fin 10) < 8 by decide)
  have h89 := hb_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, hs1, _, hlin, _, _, _, _, _, _, _⟩ := sidon10_linear_bounds hb_mono hb_sidon hb0
  have hlo : 52 ≤ b 9 := by omega
  by_cases hle : b 9 ≤ 54
  · apply packet_reject hb_mono hb_sidon hb0 (mode := 0) (fun _ => rfl)
    have hcases : b 9 = 52 ∨ b 9 = 53 ∨ b 9 = 54 := by omega
    rcases hcases with h | h | h
    · exact checkPair_transport rfl h cert52
    · exact checkPair_transport rfl h cert53
    · exact checkPair_transport rfl h cert54
  · have hf : ∀ i, isForb10 (10 + e 0) (b i) = false :=
      fun i => forbid57 (e 0) (e i) (he_ge0 i) (he_mem i)
    have hcases := large_endpoints (e 0) (e 9) (b 9) h0 h9 hb9b hle
    obtain ⟨hc_mono, hcS, hc0, hc9, _, _⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
    have hfMirror (hend : e 9 = 61) : ∀ i, isForb10 11 (reflect10 b i) = false := by
      intro i
      have hi := he_mem i.rev
      have hge := he_ge0 i.rev
      have hx : 1 ≤ 62 - e i.rev ∧ 62 - e i.rev ≤ 61 ∧
          62 - e i.rev ≠ 2 ∧ 62 - e i.rev ≠ 3 ∧
          62 - e i.rev ≠ 59 ∧ 62 - e i.rev ≠ 60 := by omega
      have eqx : reflect10 b i = 62 - e i.rev - 1 := by
        change (e 9 - e 0) - (e i.rev - e 0) = _
        omega
      rw [eqx]
      exact forbid57 1 _ hx.1 hx
    rcases hcases with h | h | h | h | h | h | h
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert155)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert155)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert156)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert156)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert157)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert157)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert160)

end DisjointGolombRulersRefutation
end

section
namespace DisjointGolombRulersRefutation
open Finset Core
def checkPairHalf (mode L : ℕ) : Bool :=
  allRange 1 (2 * L - 102) fun g1 =>
    allRange 1 (2 * L - 101 - g1) fun g9 =>
      if g1 < g9 then check10ForLg1g9 mode L g1 g9 else true
lemma packet_reject_half {mode : ℕ} {a : Fin 10 → ℕ}
    (hm : StrictMono a) (hs : IsSidon (Set.range a)) (ha : a 0 = 0)
    (hf : ∀ i, isForb10 mode (a i) = false)
    (hgap : a 1 < a 9 - a 8)
    (hc : checkPairHalf mode (a 9) = true) : False := by
  have h01 := hm (show (0 : Fin 10) < 1 by decide)
  have h12 := hm (show (1 : Fin 10) < 2 by decide)
  have h18 := hm (show (1 : Fin 10) < 8 by decide)
  have h78 := hm (show (7 : Fin 10) < 8 by decide)
  have h89 := hm (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, _, _, hlin, _, _, hin, _, _, _, _⟩ := sidon10_linear_bounds hm hs ha
  rw [ha, Nat.sub_zero] at hlin
  have c1 := allRange_eq_true hc (x := a 1) (by omega) (by omega)
  have c2 := allRange_eq_true c1 (x := a 9 - a 8) (by omega) (by omega)
  simp only [hgap, ↓reduceIte] at c2
  unfold check10ForLg1g9 at c2
  have hlt : ¬ a 9 ≤ a 9 - a 8 + a 1 := by omega
  have hh : ¬ 6 * a 9 - 300 < 3 * (a 1 + (a 9 - a 8)) + 2 := by omega
  have he : a 9 - (a 9 - a 8) = a 8 := by omega
  have hr : 2 ≤ min (6 * a 9 - 300 - 3 * (a 1 + (a 9 - a 8))) (3 * (a 8 - a 1) - 91) := by
    exact le_min (by omega) (by omega)
  simp only [hlt, ↓reduceIte, hh, he, not_lt.mpr hr] at c2
  exact fact10_seq hm hs ha hf (allRange_eq_true c2 (by omega) (by omega))


attribute [local irreducible] checkPair checkPairHalf
set_option maxHeartbeats 2000000
theorem not_hasDGRIn_witness57_half
    (cert52 : checkPair 0 52 = true) (cert53 : checkPair 0 53 = true) (cert54 : checkPair 0 54 = true)
    (cert155 : checkPair 11 55 = true)
    (cert156 : checkPair 11 56 = true)
    (cert157 : checkPair 11 57 = true)
    (cert160 : checkPairHalf 11 60 = true) : ¬ HasDGRIn 1 10 witness57 := by
  rintro ⟨R, hRcard, hRmem, _⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hRcard
  obtain ⟨hsub, hcard, hs⟩ := hRmem r (by simp)
  let e := r.orderEmbOfFin hcard
  have he_mem : ∀ i : Fin 10, 1 ≤ e i ∧ e i ≤ 61 ∧ e i ≠ 2 ∧ e i ≠ 3 ∧ e i ≠ 59 ∧ e i ≠ 60 :=
    fun i => witness57_mem (hsub (orderEmbOfFin_mem r hcard i))
  have he_ge0 : ∀ i : Fin 10, e 0 ≤ e i := fun i => e.monotone (Fin.zero_le i)
  let b : Fin 10 → ℕ := fun i => e i - e 0
  have hb_mono : StrictMono b := fun i j hij => by
    have h1 := e.strictMono hij; have h2 := he_ge0 i; dsimp only [b]; omega
  have hrange : Set.range e = (r : Set ℕ) := range_orderEmbOfFin r hcard
  have hb_range : Set.range b = (fun x => x - e 0) '' (r : Set ℕ) := by
    ext y; simp only [Set.mem_range, Set.mem_image, ← hrange]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  have hb_sidon : IsSidon (Set.range b) := by
    rw [hb_range]
    refine isSidon_sub_const hs ?_
    intro x hx; rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact he_ge0 i
  have hb0 : b 0 = 0 := Nat.sub_self _
  have h0 := he_mem 0
  have h9 := he_mem 9
  have hb9b : b 9 = e 9 - e 0 := rfl
  have hb9_hi : b 9 ≤ 60 := by omega
  have h01 := hb_mono (show (0 : Fin 10) < 1 by decide)
  have h12 := hb_mono (show (1 : Fin 10) < 2 by decide)
  have h78 := hb_mono (show (7 : Fin 10) < 8 by decide)
  have h89 := hb_mono (show (8 : Fin 10) < 9 by decide)
  obtain ⟨_, _, _, hs1, _, hlin, _, _, _, _, _, _, _⟩ := sidon10_linear_bounds hb_mono hb_sidon hb0
  have hlo : 52 ≤ b 9 := by omega
  by_cases hle : b 9 ≤ 54
  · apply packet_reject hb_mono hb_sidon hb0 (mode := 0) (fun _ => rfl)
    have hcases : b 9 = 52 ∨ b 9 = 53 ∨ b 9 = 54 := by omega
    rcases hcases with h | h | h
    · exact checkPair_transport rfl h cert52
    · exact checkPair_transport rfl h cert53
    · exact checkPair_transport rfl h cert54
  · have hf : ∀ i, isForb10 (10 + e 0) (b i) = false :=
      fun i => forbid57 (e 0) (e i) (he_ge0 i) (he_mem i)
    have hcases := large_endpoints (e 0) (e 9) (b 9) h0 h9 hb9b hle
    obtain ⟨hc_mono, hcS, hc0, hc9, _, _⟩ := sidon10_reflect_seq hb_mono hb_sidon hb0
    have hfMirror (hend : e 9 = 61) : ∀ i, isForb10 11 (reflect10 b i) = false := by
      intro i
      have hi := he_mem i.rev
      have hge := he_ge0 i.rev
      have hx : 1 ≤ 62 - e i.rev ∧ 62 - e i.rev ≤ 61 ∧
          62 - e i.rev ≠ 2 ∧ 62 - e i.rev ≠ 3 ∧
          62 - e i.rev ≠ 59 ∧ 62 - e i.rev ≠ 60 := by omega
      have eqx : reflect10 b i = 62 - e i.rev - 1 := by
        change (e 9 - e 0) - (e i.rev - e 0) = _
        omega
      rw [eqx]
      exact forbid57 1 _ hx.1 hx
    rcases hcases with h | h | h | h | h | h | h
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert155)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert155)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert156)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert156)
    · exact packet_reject hb_mono hb_sidon hb0 hf (checkPair_transport (congrArg (10 + ·) h.1) h.2 cert157)
    · have hend : e 9 = 61 := by omega
      exact packet_reject hc_mono hcS hc0 (hfMirror hend) (checkPair_transport rfl (hc9.trans h.2) cert157)
    · have hn : b 1 ≠ b 9 - b 8 := sidon10_outer_gaps_ne hb_mono hb_sidon hb0
      rcases lt_or_gt_of_ne hn with hl | hr
      · have hcert : checkPairHalf (10 + e 0) (b 9) = true := by
          rw [h.1, h.2]; exact cert160
        exact packet_reject_half hb_mono hb_sidon hb0 hf hl hcert
      · have hend : e 9 = 61 := by omega
        have hflip := sidon10_reflect_seq hb_mono hb_sidon hb0
        have hg : reflect10 b 1 < reflect10 b 9 - reflect10 b 8 := by
          rw [hflip.2.2.2.2.1, hflip.2.2.2.2.2]
          exact hr
        have hcert : checkPairHalf 11 (reflect10 b 9) = true := by
          rw [hc9, h.2]
          exact cert160
        exact packet_reject_half hc_mono hcS hc0 (hfMirror hend) hg hcert


end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
theorem rangeStep {f : ℕ → Bool} {n s : ℕ}
    (h₁ : f s = true) (h₂ : allRangeGo n (s + 1) f = true) :
    allRangeGo (n + 1) s f = true := by
  change (f s && allRangeGo n (s + 1) f) = true
  rw [h₁, h₂]
  rfl
theorem rangeEnd (f : ℕ → Bool) (s : ℕ) : allRangeGo 0 s f = true := rfl
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L52G1H1 : check10ForLg1g9 0 52 1 1 = true := by decide +kernel
private theorem M0L52G1H2J1 : (check10ForLg1g9g2 0 52 1 2) 1 = true := by decide +kernel
private theorem M0L52G1H2J2 : (check10ForLg1g9g2 0 52 1 2) 2 = true := by decide +kernel
theorem M0L52G1H2 : check10ForLg1g9 0 52 1 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 52 1 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 52 1 2)) (n := 1) (s := 1) M0L52G1H2J1 (rangeStep (f := (check10ForLg1g9g2 0 52 1 2)) (n := 0) (s := 2) M0L52G1H2J2 (rangeEnd (check10ForLg1g9g2 0 52 1 2) 3))
theorem M0L52G1_ok : allRange 1 2 (check10ForLg1g9 0 52 1) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 0 52 1) = true
  exact rangeStep (f := (check10ForLg1g9 0 52 1)) (n := 1) (s := 1) M0L52G1H1 (rangeStep (f := (check10ForLg1g9 0 52 1)) (n := 0) (s := 2) M0L52G1H2 (rangeEnd (check10ForLg1g9 0 52 1) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L52G2H1J1 : (check10ForLg1g9g2 0 52 2 1) 1 = true := by decide +kernel
private theorem M0L52G2H1J2 : (check10ForLg1g9g2 0 52 2 1) 2 = true := by decide +kernel
theorem M0L52G2H1 : check10ForLg1g9 0 52 2 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 52 2 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 52 2 1)) (n := 1) (s := 1) M0L52G2H1J1 (rangeStep (f := (check10ForLg1g9g2 0 52 2 1)) (n := 0) (s := 2) M0L52G2H1J2 (rangeEnd (check10ForLg1g9g2 0 52 2 1) 3))
theorem M0L52G2_ok : allRange 1 1 (check10ForLg1g9 0 52 2) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 0 52 2) = true
  exact rangeStep (f := (check10ForLg1g9 0 52 2)) (n := 0) (s := 1) M0L52G2H1 (rangeEnd (check10ForLg1g9 0 52 2) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L53G1H1 : check10ForLg1g9 0 53 1 1 = true := by decide +kernel
private theorem M0L53G1H2J1 : (check10ForLg1g9g2 0 53 1 2) 1 = true := by decide +kernel
private theorem M0L53G1H2J2 : (check10ForLg1g9g2 0 53 1 2) 2 = true := by decide +kernel
private theorem M0L53G1H2J3 : (check10ForLg1g9g2 0 53 1 2) 3 = true := by decide +kernel
private theorem M0L53G1H2J4 : (check10ForLg1g9g2 0 53 1 2) 4 = true := by decide +kernel
private theorem M0L53G1H2J5 : (check10ForLg1g9g2 0 53 1 2) 5 = true := by decide +kernel
private theorem M0L53G1H2J6 : (check10ForLg1g9g2 0 53 1 2) 6 = true := by decide +kernel
private theorem M0L53G1H2J7 : (check10ForLg1g9g2 0 53 1 2) 7 = true := by decide +kernel
private theorem M0L53G1H2J8 : (check10ForLg1g9g2 0 53 1 2) 8 = true := by decide +kernel
theorem M0L53G1H2 : check10ForLg1g9 0 53 1 2 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 53 1 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 7) (s := 1) M0L53G1H2J1 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 6) (s := 2) M0L53G1H2J2 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 5) (s := 3) M0L53G1H2J3 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 4) (s := 4) M0L53G1H2J4 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 3) (s := 5) M0L53G1H2J5 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 2) (s := 6) M0L53G1H2J6 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 1) (s := 7) M0L53G1H2J7 (rangeStep (f := (check10ForLg1g9g2 0 53 1 2)) (n := 0) (s := 8) M0L53G1H2J8 (rangeEnd (check10ForLg1g9g2 0 53 1 2) 9))))))))
private theorem M0L53G1H3J1 : (check10ForLg1g9g2 0 53 1 3) 1 = true := by decide +kernel
private theorem M0L53G1H3J2 : (check10ForLg1g9g2 0 53 1 3) 2 = true := by decide +kernel
private theorem M0L53G1H3J3 : (check10ForLg1g9g2 0 53 1 3) 3 = true := by decide +kernel
private theorem M0L53G1H3J4 : (check10ForLg1g9g2 0 53 1 3) 4 = true := by decide +kernel
private theorem M0L53G1H3J5 : (check10ForLg1g9g2 0 53 1 3) 5 = true := by decide +kernel
theorem M0L53G1H3 : check10ForLg1g9 0 53 1 3 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 53 1 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 1 3)) (n := 4) (s := 1) M0L53G1H3J1 (rangeStep (f := (check10ForLg1g9g2 0 53 1 3)) (n := 3) (s := 2) M0L53G1H3J2 (rangeStep (f := (check10ForLg1g9g2 0 53 1 3)) (n := 2) (s := 3) M0L53G1H3J3 (rangeStep (f := (check10ForLg1g9g2 0 53 1 3)) (n := 1) (s := 4) M0L53G1H3J4 (rangeStep (f := (check10ForLg1g9g2 0 53 1 3)) (n := 0) (s := 5) M0L53G1H3J5 (rangeEnd (check10ForLg1g9g2 0 53 1 3) 6)))))
private theorem M0L53G1H4J1 : (check10ForLg1g9g2 0 53 1 4) 1 = true := by decide +kernel
private theorem M0L53G1H4J2 : (check10ForLg1g9g2 0 53 1 4) 2 = true := by decide +kernel
theorem M0L53G1H4 : check10ForLg1g9 0 53 1 4 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 53 1 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 1 4)) (n := 1) (s := 1) M0L53G1H4J1 (rangeStep (f := (check10ForLg1g9g2 0 53 1 4)) (n := 0) (s := 2) M0L53G1H4J2 (rangeEnd (check10ForLg1g9g2 0 53 1 4) 3))
theorem M0L53G1_ok : allRange 1 4 (check10ForLg1g9 0 53 1) = true := by
  change allRangeGo 4 1 (check10ForLg1g9 0 53 1) = true
  exact rangeStep (f := (check10ForLg1g9 0 53 1)) (n := 3) (s := 1) M0L53G1H1 (rangeStep (f := (check10ForLg1g9 0 53 1)) (n := 2) (s := 2) M0L53G1H2 (rangeStep (f := (check10ForLg1g9 0 53 1)) (n := 1) (s := 3) M0L53G1H3 (rangeStep (f := (check10ForLg1g9 0 53 1)) (n := 0) (s := 4) M0L53G1H4 (rangeEnd (check10ForLg1g9 0 53 1) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L53G2H1J1 : (check10ForLg1g9g2 0 53 2 1) 1 = true := by decide +kernel
private theorem M0L53G2H1J2 : (check10ForLg1g9g2 0 53 2 1) 2 = true := by decide +kernel
private theorem M0L53G2H1J3 : (check10ForLg1g9g2 0 53 2 1) 3 = true := by decide +kernel
private theorem M0L53G2H1J4 : (check10ForLg1g9g2 0 53 2 1) 4 = true := by decide +kernel
private theorem M0L53G2H1J5 : (check10ForLg1g9g2 0 53 2 1) 5 = true := by decide +kernel
private theorem M0L53G2H1J6 : (check10ForLg1g9g2 0 53 2 1) 6 = true := by decide +kernel
private theorem M0L53G2H1J7 : (check10ForLg1g9g2 0 53 2 1) 7 = true := by decide +kernel
private theorem M0L53G2H1J8 : (check10ForLg1g9g2 0 53 2 1) 8 = true := by decide +kernel
theorem M0L53G2H1 : check10ForLg1g9 0 53 2 1 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 53 2 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 7) (s := 1) M0L53G2H1J1 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 6) (s := 2) M0L53G2H1J2 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 5) (s := 3) M0L53G2H1J3 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 4) (s := 4) M0L53G2H1J4 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 3) (s := 5) M0L53G2H1J5 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 2) (s := 6) M0L53G2H1J6 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 1) (s := 7) M0L53G2H1J7 (rangeStep (f := (check10ForLg1g9g2 0 53 2 1)) (n := 0) (s := 8) M0L53G2H1J8 (rangeEnd (check10ForLg1g9g2 0 53 2 1) 9))))))))
theorem M0L53G2H2 : check10ForLg1g9 0 53 2 2 = true := by decide +kernel
private theorem M0L53G2H3J1 : (check10ForLg1g9g2 0 53 2 3) 1 = true := by decide +kernel
private theorem M0L53G2H3J2 : (check10ForLg1g9g2 0 53 2 3) 2 = true := by decide +kernel
theorem M0L53G2H3 : check10ForLg1g9 0 53 2 3 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 53 2 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 2 3)) (n := 1) (s := 1) M0L53G2H3J1 (rangeStep (f := (check10ForLg1g9g2 0 53 2 3)) (n := 0) (s := 2) M0L53G2H3J2 (rangeEnd (check10ForLg1g9g2 0 53 2 3) 3))
theorem M0L53G2_ok : allRange 1 3 (check10ForLg1g9 0 53 2) = true := by
  change allRangeGo 3 1 (check10ForLg1g9 0 53 2) = true
  exact rangeStep (f := (check10ForLg1g9 0 53 2)) (n := 2) (s := 1) M0L53G2H1 (rangeStep (f := (check10ForLg1g9 0 53 2)) (n := 1) (s := 2) M0L53G2H2 (rangeStep (f := (check10ForLg1g9 0 53 2)) (n := 0) (s := 3) M0L53G2H3 (rangeEnd (check10ForLg1g9 0 53 2) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L53G3H1J1 : (check10ForLg1g9g2 0 53 3 1) 1 = true := by decide +kernel
private theorem M0L53G3H1J2 : (check10ForLg1g9g2 0 53 3 1) 2 = true := by decide +kernel
private theorem M0L53G3H1J3 : (check10ForLg1g9g2 0 53 3 1) 3 = true := by decide +kernel
private theorem M0L53G3H1J4 : (check10ForLg1g9g2 0 53 3 1) 4 = true := by decide +kernel
private theorem M0L53G3H1J5 : (check10ForLg1g9g2 0 53 3 1) 5 = true := by decide +kernel
theorem M0L53G3H1 : check10ForLg1g9 0 53 3 1 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 53 3 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 3 1)) (n := 4) (s := 1) M0L53G3H1J1 (rangeStep (f := (check10ForLg1g9g2 0 53 3 1)) (n := 3) (s := 2) M0L53G3H1J2 (rangeStep (f := (check10ForLg1g9g2 0 53 3 1)) (n := 2) (s := 3) M0L53G3H1J3 (rangeStep (f := (check10ForLg1g9g2 0 53 3 1)) (n := 1) (s := 4) M0L53G3H1J4 (rangeStep (f := (check10ForLg1g9g2 0 53 3 1)) (n := 0) (s := 5) M0L53G3H1J5 (rangeEnd (check10ForLg1g9g2 0 53 3 1) 6)))))
private theorem M0L53G3H2J1 : (check10ForLg1g9g2 0 53 3 2) 1 = true := by decide +kernel
private theorem M0L53G3H2J2 : (check10ForLg1g9g2 0 53 3 2) 2 = true := by decide +kernel
theorem M0L53G3H2 : check10ForLg1g9 0 53 3 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 53 3 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 3 2)) (n := 1) (s := 1) M0L53G3H2J1 (rangeStep (f := (check10ForLg1g9g2 0 53 3 2)) (n := 0) (s := 2) M0L53G3H2J2 (rangeEnd (check10ForLg1g9g2 0 53 3 2) 3))
theorem M0L53G3_ok : allRange 1 2 (check10ForLg1g9 0 53 3) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 0 53 3) = true
  exact rangeStep (f := (check10ForLg1g9 0 53 3)) (n := 1) (s := 1) M0L53G3H1 (rangeStep (f := (check10ForLg1g9 0 53 3)) (n := 0) (s := 2) M0L53G3H2 (rangeEnd (check10ForLg1g9 0 53 3) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L53G4H1J1 : (check10ForLg1g9g2 0 53 4 1) 1 = true := by decide +kernel
private theorem M0L53G4H1J2 : (check10ForLg1g9g2 0 53 4 1) 2 = true := by decide +kernel
theorem M0L53G4H1 : check10ForLg1g9 0 53 4 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 53 4 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 53 4 1)) (n := 1) (s := 1) M0L53G4H1J1 (rangeStep (f := (check10ForLg1g9g2 0 53 4 1)) (n := 0) (s := 2) M0L53G4H1J2 (rangeEnd (check10ForLg1g9g2 0 53 4 1) 3))
theorem M0L53G4_ok : allRange 1 1 (check10ForLg1g9 0 53 4) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 0 53 4) = true
  exact rangeStep (f := (check10ForLg1g9 0 53 4)) (n := 0) (s := 1) M0L53G4H1 (rangeEnd (check10ForLg1g9 0 53 4) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L54G1H1 : check10ForLg1g9 0 54 1 1 = true := by decide +kernel
private theorem M0L54G1H2J1 : (check10ForLg1g9g2 0 54 1 2) 1 = true := by decide +kernel
private theorem M0L54G1H2J2 : (check10ForLg1g9g2 0 54 1 2) 2 = true := by decide +kernel
private theorem M0L54G1H2J3 : (check10ForLg1g9g2 0 54 1 2) 3 = true := by decide +kernel
private theorem M0L54G1H2J4 : (check10ForLg1g9g2 0 54 1 2) 4 = true := by decide +kernel
private theorem M0L54G1H2J5 : (check10ForLg1g9g2 0 54 1 2) 5 = true := by decide +kernel
private theorem M0L54G1H2J6 : (check10ForLg1g9g2 0 54 1 2) 6 = true := by decide +kernel
private theorem M0L54G1H2J7 : (check10ForLg1g9g2 0 54 1 2) 7 = true := by decide +kernel
private theorem M0L54G1H2J8 : (check10ForLg1g9g2 0 54 1 2) 8 = true := by decide +kernel
private theorem M0L54G1H2J9 : (check10ForLg1g9g2 0 54 1 2) 9 = true := by decide +kernel
private theorem M0L54G1H2J10 : (check10ForLg1g9g2 0 54 1 2) 10 = true := by decide +kernel
private theorem M0L54G1H2J11 : (check10ForLg1g9g2 0 54 1 2) 11 = true := by decide +kernel
private theorem M0L54G1H2J12 : (check10ForLg1g9g2 0 54 1 2) 12 = true := by decide +kernel
private theorem M0L54G1H2J13 : (check10ForLg1g9g2 0 54 1 2) 13 = true := by decide +kernel
private theorem M0L54G1H2J14 : (check10ForLg1g9g2 0 54 1 2) 14 = true := by decide +kernel
theorem M0L54G1H2 : check10ForLg1g9 0 54 1 2 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 0 54 1 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 13) (s := 1) M0L54G1H2J1 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 12) (s := 2) M0L54G1H2J2 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 11) (s := 3) M0L54G1H2J3 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 10) (s := 4) M0L54G1H2J4 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 9) (s := 5) M0L54G1H2J5 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 8) (s := 6) M0L54G1H2J6 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 7) (s := 7) M0L54G1H2J7 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 6) (s := 8) M0L54G1H2J8 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 5) (s := 9) M0L54G1H2J9 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 4) (s := 10) M0L54G1H2J10 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 3) (s := 11) M0L54G1H2J11 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 2) (s := 12) M0L54G1H2J12 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 1) (s := 13) M0L54G1H2J13 (rangeStep (f := (check10ForLg1g9g2 0 54 1 2)) (n := 0) (s := 14) M0L54G1H2J14 (rangeEnd (check10ForLg1g9g2 0 54 1 2) 15))))))))))))))
private theorem M0L54G1H3J1 : (check10ForLg1g9g2 0 54 1 3) 1 = true := by decide +kernel
private theorem M0L54G1H3J2 : (check10ForLg1g9g2 0 54 1 3) 2 = true := by decide +kernel
private theorem M0L54G1H3J3 : (check10ForLg1g9g2 0 54 1 3) 3 = true := by decide +kernel
private theorem M0L54G1H3J4 : (check10ForLg1g9g2 0 54 1 3) 4 = true := by decide +kernel
private theorem M0L54G1H3J5 : (check10ForLg1g9g2 0 54 1 3) 5 = true := by decide +kernel
private theorem M0L54G1H3J6 : (check10ForLg1g9g2 0 54 1 3) 6 = true := by decide +kernel
private theorem M0L54G1H3J7 : (check10ForLg1g9g2 0 54 1 3) 7 = true := by decide +kernel
private theorem M0L54G1H3J8 : (check10ForLg1g9g2 0 54 1 3) 8 = true := by decide +kernel
private theorem M0L54G1H3J9 : (check10ForLg1g9g2 0 54 1 3) 9 = true := by decide +kernel
private theorem M0L54G1H3J10 : (check10ForLg1g9g2 0 54 1 3) 10 = true := by decide +kernel
private theorem M0L54G1H3J11 : (check10ForLg1g9g2 0 54 1 3) 11 = true := by decide +kernel
theorem M0L54G1H3 : check10ForLg1g9 0 54 1 3 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 0 54 1 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 10) (s := 1) M0L54G1H3J1 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 9) (s := 2) M0L54G1H3J2 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 8) (s := 3) M0L54G1H3J3 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 7) (s := 4) M0L54G1H3J4 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 6) (s := 5) M0L54G1H3J5 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 5) (s := 6) M0L54G1H3J6 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 4) (s := 7) M0L54G1H3J7 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 3) (s := 8) M0L54G1H3J8 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 2) (s := 9) M0L54G1H3J9 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 1) (s := 10) M0L54G1H3J10 (rangeStep (f := (check10ForLg1g9g2 0 54 1 3)) (n := 0) (s := 11) M0L54G1H3J11 (rangeEnd (check10ForLg1g9g2 0 54 1 3) 12)))))))))))
private theorem M0L54G1H4J1 : (check10ForLg1g9g2 0 54 1 4) 1 = true := by decide +kernel
private theorem M0L54G1H4J2 : (check10ForLg1g9g2 0 54 1 4) 2 = true := by decide +kernel
private theorem M0L54G1H4J3 : (check10ForLg1g9g2 0 54 1 4) 3 = true := by decide +kernel
private theorem M0L54G1H4J4 : (check10ForLg1g9g2 0 54 1 4) 4 = true := by decide +kernel
private theorem M0L54G1H4J5 : (check10ForLg1g9g2 0 54 1 4) 5 = true := by decide +kernel
private theorem M0L54G1H4J6 : (check10ForLg1g9g2 0 54 1 4) 6 = true := by decide +kernel
private theorem M0L54G1H4J7 : (check10ForLg1g9g2 0 54 1 4) 7 = true := by decide +kernel
private theorem M0L54G1H4J8 : (check10ForLg1g9g2 0 54 1 4) 8 = true := by decide +kernel
theorem M0L54G1H4 : check10ForLg1g9 0 54 1 4 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 54 1 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 7) (s := 1) M0L54G1H4J1 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 6) (s := 2) M0L54G1H4J2 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 5) (s := 3) M0L54G1H4J3 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 4) (s := 4) M0L54G1H4J4 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 3) (s := 5) M0L54G1H4J5 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 2) (s := 6) M0L54G1H4J6 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 1) (s := 7) M0L54G1H4J7 (rangeStep (f := (check10ForLg1g9g2 0 54 1 4)) (n := 0) (s := 8) M0L54G1H4J8 (rangeEnd (check10ForLg1g9g2 0 54 1 4) 9))))))))
private theorem M0L54G1H5J1 : (check10ForLg1g9g2 0 54 1 5) 1 = true := by decide +kernel
private theorem M0L54G1H5J2 : (check10ForLg1g9g2 0 54 1 5) 2 = true := by decide +kernel
private theorem M0L54G1H5J3 : (check10ForLg1g9g2 0 54 1 5) 3 = true := by decide +kernel
private theorem M0L54G1H5J4 : (check10ForLg1g9g2 0 54 1 5) 4 = true := by decide +kernel
private theorem M0L54G1H5J5 : (check10ForLg1g9g2 0 54 1 5) 5 = true := by decide +kernel
theorem M0L54G1H5 : check10ForLg1g9 0 54 1 5 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 54 1 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 1 5)) (n := 4) (s := 1) M0L54G1H5J1 (rangeStep (f := (check10ForLg1g9g2 0 54 1 5)) (n := 3) (s := 2) M0L54G1H5J2 (rangeStep (f := (check10ForLg1g9g2 0 54 1 5)) (n := 2) (s := 3) M0L54G1H5J3 (rangeStep (f := (check10ForLg1g9g2 0 54 1 5)) (n := 1) (s := 4) M0L54G1H5J4 (rangeStep (f := (check10ForLg1g9g2 0 54 1 5)) (n := 0) (s := 5) M0L54G1H5J5 (rangeEnd (check10ForLg1g9g2 0 54 1 5) 6)))))
private theorem M0L54G1H6J1 : (check10ForLg1g9g2 0 54 1 6) 1 = true := by decide +kernel
private theorem M0L54G1H6J2 : (check10ForLg1g9g2 0 54 1 6) 2 = true := by decide +kernel
theorem M0L54G1H6 : check10ForLg1g9 0 54 1 6 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 1 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 1 6)) (n := 1) (s := 1) M0L54G1H6J1 (rangeStep (f := (check10ForLg1g9g2 0 54 1 6)) (n := 0) (s := 2) M0L54G1H6J2 (rangeEnd (check10ForLg1g9g2 0 54 1 6) 3))
theorem M0L54G1_ok : allRange 1 6 (check10ForLg1g9 0 54 1) = true := by
  change allRangeGo 6 1 (check10ForLg1g9 0 54 1) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 5) (s := 1) M0L54G1H1 (rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 4) (s := 2) M0L54G1H2 (rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 3) (s := 3) M0L54G1H3 (rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 2) (s := 4) M0L54G1H4 (rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 1) (s := 5) M0L54G1H5 (rangeStep (f := (check10ForLg1g9 0 54 1)) (n := 0) (s := 6) M0L54G1H6 (rangeEnd (check10ForLg1g9 0 54 1) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L54G2H1J1 : (check10ForLg1g9g2 0 54 2 1) 1 = true := by decide +kernel
private theorem M0L54G2H1J2 : (check10ForLg1g9g2 0 54 2 1) 2 = true := by decide +kernel
private theorem M0L54G2H1J3 : (check10ForLg1g9g2 0 54 2 1) 3 = true := by decide +kernel
private theorem M0L54G2H1J4 : (check10ForLg1g9g2 0 54 2 1) 4 = true := by decide +kernel
private theorem M0L54G2H1J5 : (check10ForLg1g9g2 0 54 2 1) 5 = true := by decide +kernel
private theorem M0L54G2H1J6 : (check10ForLg1g9g2 0 54 2 1) 6 = true := by decide +kernel
private theorem M0L54G2H1J7 : (check10ForLg1g9g2 0 54 2 1) 7 = true := by decide +kernel
private theorem M0L54G2H1J8 : (check10ForLg1g9g2 0 54 2 1) 8 = true := by decide +kernel
private theorem M0L54G2H1J9 : (check10ForLg1g9g2 0 54 2 1) 9 = true := by decide +kernel
private theorem M0L54G2H1J10 : (check10ForLg1g9g2 0 54 2 1) 10 = true := by decide +kernel
private theorem M0L54G2H1J11 : (check10ForLg1g9g2 0 54 2 1) 11 = true := by decide +kernel
private theorem M0L54G2H1J12 : (check10ForLg1g9g2 0 54 2 1) 12 = true := by decide +kernel
private theorem M0L54G2H1J13 : (check10ForLg1g9g2 0 54 2 1) 13 = true := by decide +kernel
private theorem M0L54G2H1J14 : (check10ForLg1g9g2 0 54 2 1) 14 = true := by decide +kernel
theorem M0L54G2H1 : check10ForLg1g9 0 54 2 1 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 0 54 2 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 13) (s := 1) M0L54G2H1J1 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 12) (s := 2) M0L54G2H1J2 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 11) (s := 3) M0L54G2H1J3 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 10) (s := 4) M0L54G2H1J4 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 9) (s := 5) M0L54G2H1J5 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 8) (s := 6) M0L54G2H1J6 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 7) (s := 7) M0L54G2H1J7 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 6) (s := 8) M0L54G2H1J8 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 5) (s := 9) M0L54G2H1J9 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 4) (s := 10) M0L54G2H1J10 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 3) (s := 11) M0L54G2H1J11 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 2) (s := 12) M0L54G2H1J12 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 1) (s := 13) M0L54G2H1J13 (rangeStep (f := (check10ForLg1g9g2 0 54 2 1)) (n := 0) (s := 14) M0L54G2H1J14 (rangeEnd (check10ForLg1g9g2 0 54 2 1) 15))))))))))))))
theorem M0L54G2H2 : check10ForLg1g9 0 54 2 2 = true := by decide +kernel
private theorem M0L54G2H3J1 : (check10ForLg1g9g2 0 54 2 3) 1 = true := by decide +kernel
private theorem M0L54G2H3J2 : (check10ForLg1g9g2 0 54 2 3) 2 = true := by decide +kernel
private theorem M0L54G2H3J3 : (check10ForLg1g9g2 0 54 2 3) 3 = true := by decide +kernel
private theorem M0L54G2H3J4 : (check10ForLg1g9g2 0 54 2 3) 4 = true := by decide +kernel
private theorem M0L54G2H3J5 : (check10ForLg1g9g2 0 54 2 3) 5 = true := by decide +kernel
private theorem M0L54G2H3J6 : (check10ForLg1g9g2 0 54 2 3) 6 = true := by decide +kernel
private theorem M0L54G2H3J7 : (check10ForLg1g9g2 0 54 2 3) 7 = true := by decide +kernel
private theorem M0L54G2H3J8 : (check10ForLg1g9g2 0 54 2 3) 8 = true := by decide +kernel
theorem M0L54G2H3 : check10ForLg1g9 0 54 2 3 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 54 2 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 7) (s := 1) M0L54G2H3J1 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 6) (s := 2) M0L54G2H3J2 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 5) (s := 3) M0L54G2H3J3 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 4) (s := 4) M0L54G2H3J4 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 3) (s := 5) M0L54G2H3J5 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 2) (s := 6) M0L54G2H3J6 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 1) (s := 7) M0L54G2H3J7 (rangeStep (f := (check10ForLg1g9g2 0 54 2 3)) (n := 0) (s := 8) M0L54G2H3J8 (rangeEnd (check10ForLg1g9g2 0 54 2 3) 9))))))))
private theorem M0L54G2H4J1 : (check10ForLg1g9g2 0 54 2 4) 1 = true := by decide +kernel
private theorem M0L54G2H4J2 : (check10ForLg1g9g2 0 54 2 4) 2 = true := by decide +kernel
private theorem M0L54G2H4J3 : (check10ForLg1g9g2 0 54 2 4) 3 = true := by decide +kernel
private theorem M0L54G2H4J4 : (check10ForLg1g9g2 0 54 2 4) 4 = true := by decide +kernel
private theorem M0L54G2H4J5 : (check10ForLg1g9g2 0 54 2 4) 5 = true := by decide +kernel
theorem M0L54G2H4 : check10ForLg1g9 0 54 2 4 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 54 2 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 2 4)) (n := 4) (s := 1) M0L54G2H4J1 (rangeStep (f := (check10ForLg1g9g2 0 54 2 4)) (n := 3) (s := 2) M0L54G2H4J2 (rangeStep (f := (check10ForLg1g9g2 0 54 2 4)) (n := 2) (s := 3) M0L54G2H4J3 (rangeStep (f := (check10ForLg1g9g2 0 54 2 4)) (n := 1) (s := 4) M0L54G2H4J4 (rangeStep (f := (check10ForLg1g9g2 0 54 2 4)) (n := 0) (s := 5) M0L54G2H4J5 (rangeEnd (check10ForLg1g9g2 0 54 2 4) 6)))))
private theorem M0L54G2H5J1 : (check10ForLg1g9g2 0 54 2 5) 1 = true := by decide +kernel
private theorem M0L54G2H5J2 : (check10ForLg1g9g2 0 54 2 5) 2 = true := by decide +kernel
theorem M0L54G2H5 : check10ForLg1g9 0 54 2 5 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 2 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 2 5)) (n := 1) (s := 1) M0L54G2H5J1 (rangeStep (f := (check10ForLg1g9g2 0 54 2 5)) (n := 0) (s := 2) M0L54G2H5J2 (rangeEnd (check10ForLg1g9g2 0 54 2 5) 3))
theorem M0L54G2_ok : allRange 1 5 (check10ForLg1g9 0 54 2) = true := by
  change allRangeGo 5 1 (check10ForLg1g9 0 54 2) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 2)) (n := 4) (s := 1) M0L54G2H1 (rangeStep (f := (check10ForLg1g9 0 54 2)) (n := 3) (s := 2) M0L54G2H2 (rangeStep (f := (check10ForLg1g9 0 54 2)) (n := 2) (s := 3) M0L54G2H3 (rangeStep (f := (check10ForLg1g9 0 54 2)) (n := 1) (s := 4) M0L54G2H4 (rangeStep (f := (check10ForLg1g9 0 54 2)) (n := 0) (s := 5) M0L54G2H5 (rangeEnd (check10ForLg1g9 0 54 2) 6)))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L54G3H1J1 : (check10ForLg1g9g2 0 54 3 1) 1 = true := by decide +kernel
private theorem M0L54G3H1J2 : (check10ForLg1g9g2 0 54 3 1) 2 = true := by decide +kernel
private theorem M0L54G3H1J3 : (check10ForLg1g9g2 0 54 3 1) 3 = true := by decide +kernel
private theorem M0L54G3H1J4 : (check10ForLg1g9g2 0 54 3 1) 4 = true := by decide +kernel
private theorem M0L54G3H1J5 : (check10ForLg1g9g2 0 54 3 1) 5 = true := by decide +kernel
private theorem M0L54G3H1J6 : (check10ForLg1g9g2 0 54 3 1) 6 = true := by decide +kernel
private theorem M0L54G3H1J7 : (check10ForLg1g9g2 0 54 3 1) 7 = true := by decide +kernel
private theorem M0L54G3H1J8 : (check10ForLg1g9g2 0 54 3 1) 8 = true := by decide +kernel
private theorem M0L54G3H1J9 : (check10ForLg1g9g2 0 54 3 1) 9 = true := by decide +kernel
private theorem M0L54G3H1J10 : (check10ForLg1g9g2 0 54 3 1) 10 = true := by decide +kernel
private theorem M0L54G3H1J11 : (check10ForLg1g9g2 0 54 3 1) 11 = true := by decide +kernel
theorem M0L54G3H1 : check10ForLg1g9 0 54 3 1 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 0 54 3 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 10) (s := 1) M0L54G3H1J1 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 9) (s := 2) M0L54G3H1J2 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 8) (s := 3) M0L54G3H1J3 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 7) (s := 4) M0L54G3H1J4 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 6) (s := 5) M0L54G3H1J5 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 5) (s := 6) M0L54G3H1J6 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 4) (s := 7) M0L54G3H1J7 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 3) (s := 8) M0L54G3H1J8 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 2) (s := 9) M0L54G3H1J9 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 1) (s := 10) M0L54G3H1J10 (rangeStep (f := (check10ForLg1g9g2 0 54 3 1)) (n := 0) (s := 11) M0L54G3H1J11 (rangeEnd (check10ForLg1g9g2 0 54 3 1) 12)))))))))))
private theorem M0L54G3H2J1 : (check10ForLg1g9g2 0 54 3 2) 1 = true := by decide +kernel
private theorem M0L54G3H2J2 : (check10ForLg1g9g2 0 54 3 2) 2 = true := by decide +kernel
private theorem M0L54G3H2J3 : (check10ForLg1g9g2 0 54 3 2) 3 = true := by decide +kernel
private theorem M0L54G3H2J4 : (check10ForLg1g9g2 0 54 3 2) 4 = true := by decide +kernel
private theorem M0L54G3H2J5 : (check10ForLg1g9g2 0 54 3 2) 5 = true := by decide +kernel
private theorem M0L54G3H2J6 : (check10ForLg1g9g2 0 54 3 2) 6 = true := by decide +kernel
private theorem M0L54G3H2J7 : (check10ForLg1g9g2 0 54 3 2) 7 = true := by decide +kernel
private theorem M0L54G3H2J8 : (check10ForLg1g9g2 0 54 3 2) 8 = true := by decide +kernel
theorem M0L54G3H2 : check10ForLg1g9 0 54 3 2 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 54 3 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 7) (s := 1) M0L54G3H2J1 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 6) (s := 2) M0L54G3H2J2 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 5) (s := 3) M0L54G3H2J3 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 4) (s := 4) M0L54G3H2J4 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 3) (s := 5) M0L54G3H2J5 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 2) (s := 6) M0L54G3H2J6 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 1) (s := 7) M0L54G3H2J7 (rangeStep (f := (check10ForLg1g9g2 0 54 3 2)) (n := 0) (s := 8) M0L54G3H2J8 (rangeEnd (check10ForLg1g9g2 0 54 3 2) 9))))))))
theorem M0L54G3H3 : check10ForLg1g9 0 54 3 3 = true := by decide +kernel
private theorem M0L54G3H4J1 : (check10ForLg1g9g2 0 54 3 4) 1 = true := by decide +kernel
private theorem M0L54G3H4J2 : (check10ForLg1g9g2 0 54 3 4) 2 = true := by decide +kernel
theorem M0L54G3H4 : check10ForLg1g9 0 54 3 4 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 3 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 3 4)) (n := 1) (s := 1) M0L54G3H4J1 (rangeStep (f := (check10ForLg1g9g2 0 54 3 4)) (n := 0) (s := 2) M0L54G3H4J2 (rangeEnd (check10ForLg1g9g2 0 54 3 4) 3))
theorem M0L54G3_ok : allRange 1 4 (check10ForLg1g9 0 54 3) = true := by
  change allRangeGo 4 1 (check10ForLg1g9 0 54 3) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 3)) (n := 3) (s := 1) M0L54G3H1 (rangeStep (f := (check10ForLg1g9 0 54 3)) (n := 2) (s := 2) M0L54G3H2 (rangeStep (f := (check10ForLg1g9 0 54 3)) (n := 1) (s := 3) M0L54G3H3 (rangeStep (f := (check10ForLg1g9 0 54 3)) (n := 0) (s := 4) M0L54G3H4 (rangeEnd (check10ForLg1g9 0 54 3) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L54G4H1J1 : (check10ForLg1g9g2 0 54 4 1) 1 = true := by decide +kernel
private theorem M0L54G4H1J2 : (check10ForLg1g9g2 0 54 4 1) 2 = true := by decide +kernel
private theorem M0L54G4H1J3 : (check10ForLg1g9g2 0 54 4 1) 3 = true := by decide +kernel
private theorem M0L54G4H1J4 : (check10ForLg1g9g2 0 54 4 1) 4 = true := by decide +kernel
private theorem M0L54G4H1J5 : (check10ForLg1g9g2 0 54 4 1) 5 = true := by decide +kernel
private theorem M0L54G4H1J6 : (check10ForLg1g9g2 0 54 4 1) 6 = true := by decide +kernel
private theorem M0L54G4H1J7 : (check10ForLg1g9g2 0 54 4 1) 7 = true := by decide +kernel
private theorem M0L54G4H1J8 : (check10ForLg1g9g2 0 54 4 1) 8 = true := by decide +kernel
theorem M0L54G4H1 : check10ForLg1g9 0 54 4 1 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 0 54 4 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 7) (s := 1) M0L54G4H1J1 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 6) (s := 2) M0L54G4H1J2 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 5) (s := 3) M0L54G4H1J3 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 4) (s := 4) M0L54G4H1J4 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 3) (s := 5) M0L54G4H1J5 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 2) (s := 6) M0L54G4H1J6 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 1) (s := 7) M0L54G4H1J7 (rangeStep (f := (check10ForLg1g9g2 0 54 4 1)) (n := 0) (s := 8) M0L54G4H1J8 (rangeEnd (check10ForLg1g9g2 0 54 4 1) 9))))))))
private theorem M0L54G4H2J1 : (check10ForLg1g9g2 0 54 4 2) 1 = true := by decide +kernel
private theorem M0L54G4H2J2 : (check10ForLg1g9g2 0 54 4 2) 2 = true := by decide +kernel
private theorem M0L54G4H2J3 : (check10ForLg1g9g2 0 54 4 2) 3 = true := by decide +kernel
private theorem M0L54G4H2J4 : (check10ForLg1g9g2 0 54 4 2) 4 = true := by decide +kernel
private theorem M0L54G4H2J5 : (check10ForLg1g9g2 0 54 4 2) 5 = true := by decide +kernel
theorem M0L54G4H2 : check10ForLg1g9 0 54 4 2 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 54 4 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 4 2)) (n := 4) (s := 1) M0L54G4H2J1 (rangeStep (f := (check10ForLg1g9g2 0 54 4 2)) (n := 3) (s := 2) M0L54G4H2J2 (rangeStep (f := (check10ForLg1g9g2 0 54 4 2)) (n := 2) (s := 3) M0L54G4H2J3 (rangeStep (f := (check10ForLg1g9g2 0 54 4 2)) (n := 1) (s := 4) M0L54G4H2J4 (rangeStep (f := (check10ForLg1g9g2 0 54 4 2)) (n := 0) (s := 5) M0L54G4H2J5 (rangeEnd (check10ForLg1g9g2 0 54 4 2) 6)))))
private theorem M0L54G4H3J1 : (check10ForLg1g9g2 0 54 4 3) 1 = true := by decide +kernel
private theorem M0L54G4H3J2 : (check10ForLg1g9g2 0 54 4 3) 2 = true := by decide +kernel
theorem M0L54G4H3 : check10ForLg1g9 0 54 4 3 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 4 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 4 3)) (n := 1) (s := 1) M0L54G4H3J1 (rangeStep (f := (check10ForLg1g9g2 0 54 4 3)) (n := 0) (s := 2) M0L54G4H3J2 (rangeEnd (check10ForLg1g9g2 0 54 4 3) 3))
theorem M0L54G4_ok : allRange 1 3 (check10ForLg1g9 0 54 4) = true := by
  change allRangeGo 3 1 (check10ForLg1g9 0 54 4) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 4)) (n := 2) (s := 1) M0L54G4H1 (rangeStep (f := (check10ForLg1g9 0 54 4)) (n := 1) (s := 2) M0L54G4H2 (rangeStep (f := (check10ForLg1g9 0 54 4)) (n := 0) (s := 3) M0L54G4H3 (rangeEnd (check10ForLg1g9 0 54 4) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L54G5H1J1 : (check10ForLg1g9g2 0 54 5 1) 1 = true := by decide +kernel
private theorem M0L54G5H1J2 : (check10ForLg1g9g2 0 54 5 1) 2 = true := by decide +kernel
private theorem M0L54G5H1J3 : (check10ForLg1g9g2 0 54 5 1) 3 = true := by decide +kernel
private theorem M0L54G5H1J4 : (check10ForLg1g9g2 0 54 5 1) 4 = true := by decide +kernel
private theorem M0L54G5H1J5 : (check10ForLg1g9g2 0 54 5 1) 5 = true := by decide +kernel
theorem M0L54G5H1 : check10ForLg1g9 0 54 5 1 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 0 54 5 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 5 1)) (n := 4) (s := 1) M0L54G5H1J1 (rangeStep (f := (check10ForLg1g9g2 0 54 5 1)) (n := 3) (s := 2) M0L54G5H1J2 (rangeStep (f := (check10ForLg1g9g2 0 54 5 1)) (n := 2) (s := 3) M0L54G5H1J3 (rangeStep (f := (check10ForLg1g9g2 0 54 5 1)) (n := 1) (s := 4) M0L54G5H1J4 (rangeStep (f := (check10ForLg1g9g2 0 54 5 1)) (n := 0) (s := 5) M0L54G5H1J5 (rangeEnd (check10ForLg1g9g2 0 54 5 1) 6)))))
private theorem M0L54G5H2J1 : (check10ForLg1g9g2 0 54 5 2) 1 = true := by decide +kernel
private theorem M0L54G5H2J2 : (check10ForLg1g9g2 0 54 5 2) 2 = true := by decide +kernel
theorem M0L54G5H2 : check10ForLg1g9 0 54 5 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 5 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 5 2)) (n := 1) (s := 1) M0L54G5H2J1 (rangeStep (f := (check10ForLg1g9g2 0 54 5 2)) (n := 0) (s := 2) M0L54G5H2J2 (rangeEnd (check10ForLg1g9g2 0 54 5 2) 3))
theorem M0L54G5_ok : allRange 1 2 (check10ForLg1g9 0 54 5) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 0 54 5) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 5)) (n := 1) (s := 1) M0L54G5H1 (rangeStep (f := (check10ForLg1g9 0 54 5)) (n := 0) (s := 2) M0L54G5H2 (rangeEnd (check10ForLg1g9 0 54 5) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M0L54G6H1J1 : (check10ForLg1g9g2 0 54 6 1) 1 = true := by decide +kernel
private theorem M0L54G6H1J2 : (check10ForLg1g9g2 0 54 6 1) 2 = true := by decide +kernel
theorem M0L54G6H1 : check10ForLg1g9 0 54 6 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 0 54 6 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 0 54 6 1)) (n := 1) (s := 1) M0L54G6H1J1 (rangeStep (f := (check10ForLg1g9g2 0 54 6 1)) (n := 0) (s := 2) M0L54G6H1J2 (rangeEnd (check10ForLg1g9g2 0 54 6 1) 3))
theorem M0L54G6_ok : allRange 1 1 (check10ForLg1g9 0 54 6) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 0 54 6) = true
  exact rangeStep (f := (check10ForLg1g9 0 54 6)) (n := 0) (s := 1) M0L54G6H1 (rangeEnd (check10ForLg1g9 0 54 6) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L55G1H1 : check10ForLg1g9 11 55 1 1 = true := by decide +kernel
theorem M11L55G1H2 : check10ForLg1g9 11 55 1 2 = true := by decide +kernel
theorem M11L55G1H3 : check10ForLg1g9 11 55 1 3 = true := by decide +kernel
theorem M11L55G1H4 : check10ForLg1g9 11 55 1 4 = true := by decide +kernel
theorem M11L55G1H5 : check10ForLg1g9 11 55 1 5 = true := by decide +kernel
theorem M11L55G1H6 : check10ForLg1g9 11 55 1 6 = true := by decide +kernel
theorem M11L55G1H7 : check10ForLg1g9 11 55 1 7 = true := by decide +kernel
theorem M11L55G1H8 : check10ForLg1g9 11 55 1 8 = true := by decide +kernel
theorem M11L55G1_ok : allRange 1 8 (check10ForLg1g9 11 55 1) = true := by
  change allRangeGo 8 1 (check10ForLg1g9 11 55 1) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 7) (s := 1) M11L55G1H1 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 6) (s := 2) M11L55G1H2 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 5) (s := 3) M11L55G1H3 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 4) (s := 4) M11L55G1H4 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 3) (s := 5) M11L55G1H5 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 2) (s := 6) M11L55G1H6 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 1) (s := 7) M11L55G1H7 (rangeStep (f := (check10ForLg1g9 11 55 1)) (n := 0) (s := 8) M11L55G1H8 (rangeEnd (check10ForLg1g9 11 55 1) 9))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L55G2H1 : check10ForLg1g9 11 55 2 1 = true := by decide +kernel
theorem M11L55G2H2 : check10ForLg1g9 11 55 2 2 = true := by decide +kernel
theorem M11L55G2H3 : check10ForLg1g9 11 55 2 3 = true := by decide +kernel
theorem M11L55G2H4 : check10ForLg1g9 11 55 2 4 = true := by decide +kernel
theorem M11L55G2H5 : check10ForLg1g9 11 55 2 5 = true := by decide +kernel
theorem M11L55G2H6 : check10ForLg1g9 11 55 2 6 = true := by decide +kernel
theorem M11L55G2H7 : check10ForLg1g9 11 55 2 7 = true := by decide +kernel
theorem M11L55G2_ok : allRange 1 7 (check10ForLg1g9 11 55 2) = true := by
  change allRangeGo 7 1 (check10ForLg1g9 11 55 2) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 6) (s := 1) M11L55G2H1 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 5) (s := 2) M11L55G2H2 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 4) (s := 3) M11L55G2H3 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 3) (s := 4) M11L55G2H4 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 2) (s := 5) M11L55G2H5 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 1) (s := 6) M11L55G2H6 (rangeStep (f := (check10ForLg1g9 11 55 2)) (n := 0) (s := 7) M11L55G2H7 (rangeEnd (check10ForLg1g9 11 55 2) 8)))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G3H1J1 : (check10ForLg1g9g2 11 55 3 1) 1 = true := by decide +kernel
private theorem M11L55G3H1J2 : (check10ForLg1g9g2 11 55 3 1) 2 = true := by decide +kernel
private theorem M11L55G3H1J3 : (check10ForLg1g9g2 11 55 3 1) 3 = true := by decide +kernel
private theorem M11L55G3H1J4 : (check10ForLg1g9g2 11 55 3 1) 4 = true := by decide +kernel
private theorem M11L55G3H1J5 : (check10ForLg1g9g2 11 55 3 1) 5 = true := by decide +kernel
private theorem M11L55G3H1J6 : (check10ForLg1g9g2 11 55 3 1) 6 = true := by decide +kernel
private theorem M11L55G3H1J7 : (check10ForLg1g9g2 11 55 3 1) 7 = true := by decide +kernel
private theorem M11L55G3H1J8 : (check10ForLg1g9g2 11 55 3 1) 8 = true := by decide +kernel
private theorem M11L55G3H1J9 : (check10ForLg1g9g2 11 55 3 1) 9 = true := by decide +kernel
private theorem M11L55G3H1J10 : (check10ForLg1g9g2 11 55 3 1) 10 = true := by decide +kernel
private theorem M11L55G3H1J11 : (check10ForLg1g9g2 11 55 3 1) 11 = true := by decide +kernel
private theorem M11L55G3H1J12 : (check10ForLg1g9g2 11 55 3 1) 12 = true := by decide +kernel
private theorem M11L55G3H1J13 : (check10ForLg1g9g2 11 55 3 1) 13 = true := by decide +kernel
private theorem M11L55G3H1J14 : (check10ForLg1g9g2 11 55 3 1) 14 = true := by decide +kernel
private theorem M11L55G3H1J15 : (check10ForLg1g9g2 11 55 3 1) 15 = true := by decide +kernel
private theorem M11L55G3H1J16 : (check10ForLg1g9g2 11 55 3 1) 16 = true := by decide +kernel
private theorem M11L55G3H1J17 : (check10ForLg1g9g2 11 55 3 1) 17 = true := by decide +kernel
theorem M11L55G3H1 : check10ForLg1g9 11 55 3 1 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 55 3 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 16) (s := 1) M11L55G3H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 15) (s := 2) M11L55G3H1J2 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 14) (s := 3) M11L55G3H1J3 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 13) (s := 4) M11L55G3H1J4 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 12) (s := 5) M11L55G3H1J5 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 11) (s := 6) M11L55G3H1J6 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 10) (s := 7) M11L55G3H1J7 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 9) (s := 8) M11L55G3H1J8 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 8) (s := 9) M11L55G3H1J9 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 7) (s := 10) M11L55G3H1J10 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 6) (s := 11) M11L55G3H1J11 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 5) (s := 12) M11L55G3H1J12 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 4) (s := 13) M11L55G3H1J13 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 3) (s := 14) M11L55G3H1J14 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 2) (s := 15) M11L55G3H1J15 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 1) (s := 16) M11L55G3H1J16 (rangeStep (f := (check10ForLg1g9g2 11 55 3 1)) (n := 0) (s := 17) M11L55G3H1J17 (rangeEnd (check10ForLg1g9g2 11 55 3 1) 18)))))))))))))))))
private theorem M11L55G3H2J1 : (check10ForLg1g9g2 11 55 3 2) 1 = true := by decide +kernel
private theorem M11L55G3H2J2 : (check10ForLg1g9g2 11 55 3 2) 2 = true := by decide +kernel
private theorem M11L55G3H2J3 : (check10ForLg1g9g2 11 55 3 2) 3 = true := by decide +kernel
private theorem M11L55G3H2J4 : (check10ForLg1g9g2 11 55 3 2) 4 = true := by decide +kernel
private theorem M11L55G3H2J5 : (check10ForLg1g9g2 11 55 3 2) 5 = true := by decide +kernel
private theorem M11L55G3H2J6 : (check10ForLg1g9g2 11 55 3 2) 6 = true := by decide +kernel
private theorem M11L55G3H2J7 : (check10ForLg1g9g2 11 55 3 2) 7 = true := by decide +kernel
private theorem M11L55G3H2J8 : (check10ForLg1g9g2 11 55 3 2) 8 = true := by decide +kernel
private theorem M11L55G3H2J9 : (check10ForLg1g9g2 11 55 3 2) 9 = true := by decide +kernel
private theorem M11L55G3H2J10 : (check10ForLg1g9g2 11 55 3 2) 10 = true := by decide +kernel
private theorem M11L55G3H2J11 : (check10ForLg1g9g2 11 55 3 2) 11 = true := by decide +kernel
private theorem M11L55G3H2J12 : (check10ForLg1g9g2 11 55 3 2) 12 = true := by decide +kernel
private theorem M11L55G3H2J13 : (check10ForLg1g9g2 11 55 3 2) 13 = true := by decide +kernel
private theorem M11L55G3H2J14 : (check10ForLg1g9g2 11 55 3 2) 14 = true := by decide +kernel
theorem M11L55G3H2 : check10ForLg1g9 11 55 3 2 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 55 3 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 13) (s := 1) M11L55G3H2J1 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 12) (s := 2) M11L55G3H2J2 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 11) (s := 3) M11L55G3H2J3 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 10) (s := 4) M11L55G3H2J4 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 9) (s := 5) M11L55G3H2J5 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 8) (s := 6) M11L55G3H2J6 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 7) (s := 7) M11L55G3H2J7 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 6) (s := 8) M11L55G3H2J8 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 5) (s := 9) M11L55G3H2J9 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 4) (s := 10) M11L55G3H2J10 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 3) (s := 11) M11L55G3H2J11 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 2) (s := 12) M11L55G3H2J12 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 1) (s := 13) M11L55G3H2J13 (rangeStep (f := (check10ForLg1g9g2 11 55 3 2)) (n := 0) (s := 14) M11L55G3H2J14 (rangeEnd (check10ForLg1g9g2 11 55 3 2) 15))))))))))))))
theorem M11L55G3H3 : check10ForLg1g9 11 55 3 3 = true := by decide +kernel
private theorem M11L55G3H4J1 : (check10ForLg1g9g2 11 55 3 4) 1 = true := by decide +kernel
private theorem M11L55G3H4J2 : (check10ForLg1g9g2 11 55 3 4) 2 = true := by decide +kernel
private theorem M11L55G3H4J3 : (check10ForLg1g9g2 11 55 3 4) 3 = true := by decide +kernel
private theorem M11L55G3H4J4 : (check10ForLg1g9g2 11 55 3 4) 4 = true := by decide +kernel
private theorem M11L55G3H4J5 : (check10ForLg1g9g2 11 55 3 4) 5 = true := by decide +kernel
private theorem M11L55G3H4J6 : (check10ForLg1g9g2 11 55 3 4) 6 = true := by decide +kernel
private theorem M11L55G3H4J7 : (check10ForLg1g9g2 11 55 3 4) 7 = true := by decide +kernel
private theorem M11L55G3H4J8 : (check10ForLg1g9g2 11 55 3 4) 8 = true := by decide +kernel
theorem M11L55G3H4 : check10ForLg1g9 11 55 3 4 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 55 3 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 7) (s := 1) M11L55G3H4J1 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 6) (s := 2) M11L55G3H4J2 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 5) (s := 3) M11L55G3H4J3 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 4) (s := 4) M11L55G3H4J4 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 3) (s := 5) M11L55G3H4J5 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 2) (s := 6) M11L55G3H4J6 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 1) (s := 7) M11L55G3H4J7 (rangeStep (f := (check10ForLg1g9g2 11 55 3 4)) (n := 0) (s := 8) M11L55G3H4J8 (rangeEnd (check10ForLg1g9g2 11 55 3 4) 9))))))))
private theorem M11L55G3H5J1 : (check10ForLg1g9g2 11 55 3 5) 1 = true := by decide +kernel
private theorem M11L55G3H5J2 : (check10ForLg1g9g2 11 55 3 5) 2 = true := by decide +kernel
private theorem M11L55G3H5J3 : (check10ForLg1g9g2 11 55 3 5) 3 = true := by decide +kernel
private theorem M11L55G3H5J4 : (check10ForLg1g9g2 11 55 3 5) 4 = true := by decide +kernel
private theorem M11L55G3H5J5 : (check10ForLg1g9g2 11 55 3 5) 5 = true := by decide +kernel
theorem M11L55G3H5 : check10ForLg1g9 11 55 3 5 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 55 3 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 3 5)) (n := 4) (s := 1) M11L55G3H5J1 (rangeStep (f := (check10ForLg1g9g2 11 55 3 5)) (n := 3) (s := 2) M11L55G3H5J2 (rangeStep (f := (check10ForLg1g9g2 11 55 3 5)) (n := 2) (s := 3) M11L55G3H5J3 (rangeStep (f := (check10ForLg1g9g2 11 55 3 5)) (n := 1) (s := 4) M11L55G3H5J4 (rangeStep (f := (check10ForLg1g9g2 11 55 3 5)) (n := 0) (s := 5) M11L55G3H5J5 (rangeEnd (check10ForLg1g9g2 11 55 3 5) 6)))))
private theorem M11L55G3H6J1 : (check10ForLg1g9g2 11 55 3 6) 1 = true := by decide +kernel
private theorem M11L55G3H6J2 : (check10ForLg1g9g2 11 55 3 6) 2 = true := by decide +kernel
theorem M11L55G3H6 : check10ForLg1g9 11 55 3 6 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 3 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 3 6)) (n := 1) (s := 1) M11L55G3H6J1 (rangeStep (f := (check10ForLg1g9g2 11 55 3 6)) (n := 0) (s := 2) M11L55G3H6J2 (rangeEnd (check10ForLg1g9g2 11 55 3 6) 3))
theorem M11L55G3_ok : allRange 1 6 (check10ForLg1g9 11 55 3) = true := by
  change allRangeGo 6 1 (check10ForLg1g9 11 55 3) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 5) (s := 1) M11L55G3H1 (rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 4) (s := 2) M11L55G3H2 (rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 3) (s := 3) M11L55G3H3 (rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 2) (s := 4) M11L55G3H4 (rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 1) (s := 5) M11L55G3H5 (rangeStep (f := (check10ForLg1g9 11 55 3)) (n := 0) (s := 6) M11L55G3H6 (rangeEnd (check10ForLg1g9 11 55 3) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G4H1J1 : (check10ForLg1g9g2 11 55 4 1) 1 = true := by decide +kernel
private theorem M11L55G4H1J2 : (check10ForLg1g9g2 11 55 4 1) 2 = true := by decide +kernel
private theorem M11L55G4H1J3 : (check10ForLg1g9g2 11 55 4 1) 3 = true := by decide +kernel
private theorem M11L55G4H1J4 : (check10ForLg1g9g2 11 55 4 1) 4 = true := by decide +kernel
private theorem M11L55G4H1J5 : (check10ForLg1g9g2 11 55 4 1) 5 = true := by decide +kernel
private theorem M11L55G4H1J6 : (check10ForLg1g9g2 11 55 4 1) 6 = true := by decide +kernel
private theorem M11L55G4H1J7 : (check10ForLg1g9g2 11 55 4 1) 7 = true := by decide +kernel
private theorem M11L55G4H1J8 : (check10ForLg1g9g2 11 55 4 1) 8 = true := by decide +kernel
private theorem M11L55G4H1J9 : (check10ForLg1g9g2 11 55 4 1) 9 = true := by decide +kernel
private theorem M11L55G4H1J10 : (check10ForLg1g9g2 11 55 4 1) 10 = true := by decide +kernel
private theorem M11L55G4H1J11 : (check10ForLg1g9g2 11 55 4 1) 11 = true := by decide +kernel
private theorem M11L55G4H1J12 : (check10ForLg1g9g2 11 55 4 1) 12 = true := by decide +kernel
private theorem M11L55G4H1J13 : (check10ForLg1g9g2 11 55 4 1) 13 = true := by decide +kernel
private theorem M11L55G4H1J14 : (check10ForLg1g9g2 11 55 4 1) 14 = true := by decide +kernel
theorem M11L55G4H1 : check10ForLg1g9 11 55 4 1 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 55 4 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 13) (s := 1) M11L55G4H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 12) (s := 2) M11L55G4H1J2 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 11) (s := 3) M11L55G4H1J3 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 10) (s := 4) M11L55G4H1J4 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 9) (s := 5) M11L55G4H1J5 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 8) (s := 6) M11L55G4H1J6 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 7) (s := 7) M11L55G4H1J7 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 6) (s := 8) M11L55G4H1J8 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 5) (s := 9) M11L55G4H1J9 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 4) (s := 10) M11L55G4H1J10 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 3) (s := 11) M11L55G4H1J11 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 2) (s := 12) M11L55G4H1J12 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 1) (s := 13) M11L55G4H1J13 (rangeStep (f := (check10ForLg1g9g2 11 55 4 1)) (n := 0) (s := 14) M11L55G4H1J14 (rangeEnd (check10ForLg1g9g2 11 55 4 1) 15))))))))))))))
private theorem M11L55G4H2J1 : (check10ForLg1g9g2 11 55 4 2) 1 = true := by decide +kernel
private theorem M11L55G4H2J2 : (check10ForLg1g9g2 11 55 4 2) 2 = true := by decide +kernel
private theorem M11L55G4H2J3 : (check10ForLg1g9g2 11 55 4 2) 3 = true := by decide +kernel
private theorem M11L55G4H2J4 : (check10ForLg1g9g2 11 55 4 2) 4 = true := by decide +kernel
private theorem M11L55G4H2J5 : (check10ForLg1g9g2 11 55 4 2) 5 = true := by decide +kernel
private theorem M11L55G4H2J6 : (check10ForLg1g9g2 11 55 4 2) 6 = true := by decide +kernel
private theorem M11L55G4H2J7 : (check10ForLg1g9g2 11 55 4 2) 7 = true := by decide +kernel
private theorem M11L55G4H2J8 : (check10ForLg1g9g2 11 55 4 2) 8 = true := by decide +kernel
private theorem M11L55G4H2J9 : (check10ForLg1g9g2 11 55 4 2) 9 = true := by decide +kernel
private theorem M11L55G4H2J10 : (check10ForLg1g9g2 11 55 4 2) 10 = true := by decide +kernel
private theorem M11L55G4H2J11 : (check10ForLg1g9g2 11 55 4 2) 11 = true := by decide +kernel
theorem M11L55G4H2 : check10ForLg1g9 11 55 4 2 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 55 4 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 10) (s := 1) M11L55G4H2J1 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 9) (s := 2) M11L55G4H2J2 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 8) (s := 3) M11L55G4H2J3 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 7) (s := 4) M11L55G4H2J4 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 6) (s := 5) M11L55G4H2J5 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 5) (s := 6) M11L55G4H2J6 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 4) (s := 7) M11L55G4H2J7 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 3) (s := 8) M11L55G4H2J8 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 2) (s := 9) M11L55G4H2J9 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 1) (s := 10) M11L55G4H2J10 (rangeStep (f := (check10ForLg1g9g2 11 55 4 2)) (n := 0) (s := 11) M11L55G4H2J11 (rangeEnd (check10ForLg1g9g2 11 55 4 2) 12)))))))))))
private theorem M11L55G4H3J1 : (check10ForLg1g9g2 11 55 4 3) 1 = true := by decide +kernel
private theorem M11L55G4H3J2 : (check10ForLg1g9g2 11 55 4 3) 2 = true := by decide +kernel
private theorem M11L55G4H3J3 : (check10ForLg1g9g2 11 55 4 3) 3 = true := by decide +kernel
private theorem M11L55G4H3J4 : (check10ForLg1g9g2 11 55 4 3) 4 = true := by decide +kernel
private theorem M11L55G4H3J5 : (check10ForLg1g9g2 11 55 4 3) 5 = true := by decide +kernel
private theorem M11L55G4H3J6 : (check10ForLg1g9g2 11 55 4 3) 6 = true := by decide +kernel
private theorem M11L55G4H3J7 : (check10ForLg1g9g2 11 55 4 3) 7 = true := by decide +kernel
private theorem M11L55G4H3J8 : (check10ForLg1g9g2 11 55 4 3) 8 = true := by decide +kernel
theorem M11L55G4H3 : check10ForLg1g9 11 55 4 3 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 55 4 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 7) (s := 1) M11L55G4H3J1 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 6) (s := 2) M11L55G4H3J2 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 5) (s := 3) M11L55G4H3J3 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 4) (s := 4) M11L55G4H3J4 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 3) (s := 5) M11L55G4H3J5 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 2) (s := 6) M11L55G4H3J6 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 1) (s := 7) M11L55G4H3J7 (rangeStep (f := (check10ForLg1g9g2 11 55 4 3)) (n := 0) (s := 8) M11L55G4H3J8 (rangeEnd (check10ForLg1g9g2 11 55 4 3) 9))))))))
theorem M11L55G4H4 : check10ForLg1g9 11 55 4 4 = true := by decide +kernel
private theorem M11L55G4H5J1 : (check10ForLg1g9g2 11 55 4 5) 1 = true := by decide +kernel
private theorem M11L55G4H5J2 : (check10ForLg1g9g2 11 55 4 5) 2 = true := by decide +kernel
theorem M11L55G4H5 : check10ForLg1g9 11 55 4 5 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 4 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 4 5)) (n := 1) (s := 1) M11L55G4H5J1 (rangeStep (f := (check10ForLg1g9g2 11 55 4 5)) (n := 0) (s := 2) M11L55G4H5J2 (rangeEnd (check10ForLg1g9g2 11 55 4 5) 3))
theorem M11L55G4_ok : allRange 1 5 (check10ForLg1g9 11 55 4) = true := by
  change allRangeGo 5 1 (check10ForLg1g9 11 55 4) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 4)) (n := 4) (s := 1) M11L55G4H1 (rangeStep (f := (check10ForLg1g9 11 55 4)) (n := 3) (s := 2) M11L55G4H2 (rangeStep (f := (check10ForLg1g9 11 55 4)) (n := 2) (s := 3) M11L55G4H3 (rangeStep (f := (check10ForLg1g9 11 55 4)) (n := 1) (s := 4) M11L55G4H4 (rangeStep (f := (check10ForLg1g9 11 55 4)) (n := 0) (s := 5) M11L55G4H5 (rangeEnd (check10ForLg1g9 11 55 4) 6)))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G5H1J1 : (check10ForLg1g9g2 11 55 5 1) 1 = true := by decide +kernel
private theorem M11L55G5H1J2 : (check10ForLg1g9g2 11 55 5 1) 2 = true := by decide +kernel
private theorem M11L55G5H1J3 : (check10ForLg1g9g2 11 55 5 1) 3 = true := by decide +kernel
private theorem M11L55G5H1J4 : (check10ForLg1g9g2 11 55 5 1) 4 = true := by decide +kernel
private theorem M11L55G5H1J5 : (check10ForLg1g9g2 11 55 5 1) 5 = true := by decide +kernel
private theorem M11L55G5H1J6 : (check10ForLg1g9g2 11 55 5 1) 6 = true := by decide +kernel
private theorem M11L55G5H1J7 : (check10ForLg1g9g2 11 55 5 1) 7 = true := by decide +kernel
private theorem M11L55G5H1J8 : (check10ForLg1g9g2 11 55 5 1) 8 = true := by decide +kernel
private theorem M11L55G5H1J9 : (check10ForLg1g9g2 11 55 5 1) 9 = true := by decide +kernel
private theorem M11L55G5H1J10 : (check10ForLg1g9g2 11 55 5 1) 10 = true := by decide +kernel
private theorem M11L55G5H1J11 : (check10ForLg1g9g2 11 55 5 1) 11 = true := by decide +kernel
theorem M11L55G5H1 : check10ForLg1g9 11 55 5 1 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 55 5 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 10) (s := 1) M11L55G5H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 9) (s := 2) M11L55G5H1J2 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 8) (s := 3) M11L55G5H1J3 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 7) (s := 4) M11L55G5H1J4 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 6) (s := 5) M11L55G5H1J5 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 5) (s := 6) M11L55G5H1J6 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 4) (s := 7) M11L55G5H1J7 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 3) (s := 8) M11L55G5H1J8 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 2) (s := 9) M11L55G5H1J9 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 1) (s := 10) M11L55G5H1J10 (rangeStep (f := (check10ForLg1g9g2 11 55 5 1)) (n := 0) (s := 11) M11L55G5H1J11 (rangeEnd (check10ForLg1g9g2 11 55 5 1) 12)))))))))))
private theorem M11L55G5H2J1 : (check10ForLg1g9g2 11 55 5 2) 1 = true := by decide +kernel
private theorem M11L55G5H2J2 : (check10ForLg1g9g2 11 55 5 2) 2 = true := by decide +kernel
private theorem M11L55G5H2J3 : (check10ForLg1g9g2 11 55 5 2) 3 = true := by decide +kernel
private theorem M11L55G5H2J4 : (check10ForLg1g9g2 11 55 5 2) 4 = true := by decide +kernel
private theorem M11L55G5H2J5 : (check10ForLg1g9g2 11 55 5 2) 5 = true := by decide +kernel
private theorem M11L55G5H2J6 : (check10ForLg1g9g2 11 55 5 2) 6 = true := by decide +kernel
private theorem M11L55G5H2J7 : (check10ForLg1g9g2 11 55 5 2) 7 = true := by decide +kernel
private theorem M11L55G5H2J8 : (check10ForLg1g9g2 11 55 5 2) 8 = true := by decide +kernel
theorem M11L55G5H2 : check10ForLg1g9 11 55 5 2 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 55 5 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 7) (s := 1) M11L55G5H2J1 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 6) (s := 2) M11L55G5H2J2 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 5) (s := 3) M11L55G5H2J3 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 4) (s := 4) M11L55G5H2J4 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 3) (s := 5) M11L55G5H2J5 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 2) (s := 6) M11L55G5H2J6 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 1) (s := 7) M11L55G5H2J7 (rangeStep (f := (check10ForLg1g9g2 11 55 5 2)) (n := 0) (s := 8) M11L55G5H2J8 (rangeEnd (check10ForLg1g9g2 11 55 5 2) 9))))))))
private theorem M11L55G5H3J1 : (check10ForLg1g9g2 11 55 5 3) 1 = true := by decide +kernel
private theorem M11L55G5H3J2 : (check10ForLg1g9g2 11 55 5 3) 2 = true := by decide +kernel
private theorem M11L55G5H3J3 : (check10ForLg1g9g2 11 55 5 3) 3 = true := by decide +kernel
private theorem M11L55G5H3J4 : (check10ForLg1g9g2 11 55 5 3) 4 = true := by decide +kernel
private theorem M11L55G5H3J5 : (check10ForLg1g9g2 11 55 5 3) 5 = true := by decide +kernel
theorem M11L55G5H3 : check10ForLg1g9 11 55 5 3 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 55 5 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 5 3)) (n := 4) (s := 1) M11L55G5H3J1 (rangeStep (f := (check10ForLg1g9g2 11 55 5 3)) (n := 3) (s := 2) M11L55G5H3J2 (rangeStep (f := (check10ForLg1g9g2 11 55 5 3)) (n := 2) (s := 3) M11L55G5H3J3 (rangeStep (f := (check10ForLg1g9g2 11 55 5 3)) (n := 1) (s := 4) M11L55G5H3J4 (rangeStep (f := (check10ForLg1g9g2 11 55 5 3)) (n := 0) (s := 5) M11L55G5H3J5 (rangeEnd (check10ForLg1g9g2 11 55 5 3) 6)))))
private theorem M11L55G5H4J1 : (check10ForLg1g9g2 11 55 5 4) 1 = true := by decide +kernel
private theorem M11L55G5H4J2 : (check10ForLg1g9g2 11 55 5 4) 2 = true := by decide +kernel
theorem M11L55G5H4 : check10ForLg1g9 11 55 5 4 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 5 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 5 4)) (n := 1) (s := 1) M11L55G5H4J1 (rangeStep (f := (check10ForLg1g9g2 11 55 5 4)) (n := 0) (s := 2) M11L55G5H4J2 (rangeEnd (check10ForLg1g9g2 11 55 5 4) 3))
theorem M11L55G5_ok : allRange 1 4 (check10ForLg1g9 11 55 5) = true := by
  change allRangeGo 4 1 (check10ForLg1g9 11 55 5) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 5)) (n := 3) (s := 1) M11L55G5H1 (rangeStep (f := (check10ForLg1g9 11 55 5)) (n := 2) (s := 2) M11L55G5H2 (rangeStep (f := (check10ForLg1g9 11 55 5)) (n := 1) (s := 3) M11L55G5H3 (rangeStep (f := (check10ForLg1g9 11 55 5)) (n := 0) (s := 4) M11L55G5H4 (rangeEnd (check10ForLg1g9 11 55 5) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G6H1J1 : (check10ForLg1g9g2 11 55 6 1) 1 = true := by decide +kernel
private theorem M11L55G6H1J2 : (check10ForLg1g9g2 11 55 6 1) 2 = true := by decide +kernel
private theorem M11L55G6H1J3 : (check10ForLg1g9g2 11 55 6 1) 3 = true := by decide +kernel
private theorem M11L55G6H1J4 : (check10ForLg1g9g2 11 55 6 1) 4 = true := by decide +kernel
private theorem M11L55G6H1J5 : (check10ForLg1g9g2 11 55 6 1) 5 = true := by decide +kernel
private theorem M11L55G6H1J6 : (check10ForLg1g9g2 11 55 6 1) 6 = true := by decide +kernel
private theorem M11L55G6H1J7 : (check10ForLg1g9g2 11 55 6 1) 7 = true := by decide +kernel
private theorem M11L55G6H1J8 : (check10ForLg1g9g2 11 55 6 1) 8 = true := by decide +kernel
theorem M11L55G6H1 : check10ForLg1g9 11 55 6 1 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 55 6 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 7) (s := 1) M11L55G6H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 6) (s := 2) M11L55G6H1J2 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 5) (s := 3) M11L55G6H1J3 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 4) (s := 4) M11L55G6H1J4 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 3) (s := 5) M11L55G6H1J5 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 2) (s := 6) M11L55G6H1J6 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 1) (s := 7) M11L55G6H1J7 (rangeStep (f := (check10ForLg1g9g2 11 55 6 1)) (n := 0) (s := 8) M11L55G6H1J8 (rangeEnd (check10ForLg1g9g2 11 55 6 1) 9))))))))
private theorem M11L55G6H2J1 : (check10ForLg1g9g2 11 55 6 2) 1 = true := by decide +kernel
private theorem M11L55G6H2J2 : (check10ForLg1g9g2 11 55 6 2) 2 = true := by decide +kernel
private theorem M11L55G6H2J3 : (check10ForLg1g9g2 11 55 6 2) 3 = true := by decide +kernel
private theorem M11L55G6H2J4 : (check10ForLg1g9g2 11 55 6 2) 4 = true := by decide +kernel
private theorem M11L55G6H2J5 : (check10ForLg1g9g2 11 55 6 2) 5 = true := by decide +kernel
theorem M11L55G6H2 : check10ForLg1g9 11 55 6 2 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 55 6 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 6 2)) (n := 4) (s := 1) M11L55G6H2J1 (rangeStep (f := (check10ForLg1g9g2 11 55 6 2)) (n := 3) (s := 2) M11L55G6H2J2 (rangeStep (f := (check10ForLg1g9g2 11 55 6 2)) (n := 2) (s := 3) M11L55G6H2J3 (rangeStep (f := (check10ForLg1g9g2 11 55 6 2)) (n := 1) (s := 4) M11L55G6H2J4 (rangeStep (f := (check10ForLg1g9g2 11 55 6 2)) (n := 0) (s := 5) M11L55G6H2J5 (rangeEnd (check10ForLg1g9g2 11 55 6 2) 6)))))
private theorem M11L55G6H3J1 : (check10ForLg1g9g2 11 55 6 3) 1 = true := by decide +kernel
private theorem M11L55G6H3J2 : (check10ForLg1g9g2 11 55 6 3) 2 = true := by decide +kernel
theorem M11L55G6H3 : check10ForLg1g9 11 55 6 3 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 6 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 6 3)) (n := 1) (s := 1) M11L55G6H3J1 (rangeStep (f := (check10ForLg1g9g2 11 55 6 3)) (n := 0) (s := 2) M11L55G6H3J2 (rangeEnd (check10ForLg1g9g2 11 55 6 3) 3))
theorem M11L55G6_ok : allRange 1 3 (check10ForLg1g9 11 55 6) = true := by
  change allRangeGo 3 1 (check10ForLg1g9 11 55 6) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 6)) (n := 2) (s := 1) M11L55G6H1 (rangeStep (f := (check10ForLg1g9 11 55 6)) (n := 1) (s := 2) M11L55G6H2 (rangeStep (f := (check10ForLg1g9 11 55 6)) (n := 0) (s := 3) M11L55G6H3 (rangeEnd (check10ForLg1g9 11 55 6) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G7H1J1 : (check10ForLg1g9g2 11 55 7 1) 1 = true := by decide +kernel
private theorem M11L55G7H1J2 : (check10ForLg1g9g2 11 55 7 1) 2 = true := by decide +kernel
private theorem M11L55G7H1J3 : (check10ForLg1g9g2 11 55 7 1) 3 = true := by decide +kernel
private theorem M11L55G7H1J4 : (check10ForLg1g9g2 11 55 7 1) 4 = true := by decide +kernel
private theorem M11L55G7H1J5 : (check10ForLg1g9g2 11 55 7 1) 5 = true := by decide +kernel
theorem M11L55G7H1 : check10ForLg1g9 11 55 7 1 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 55 7 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 7 1)) (n := 4) (s := 1) M11L55G7H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 7 1)) (n := 3) (s := 2) M11L55G7H1J2 (rangeStep (f := (check10ForLg1g9g2 11 55 7 1)) (n := 2) (s := 3) M11L55G7H1J3 (rangeStep (f := (check10ForLg1g9g2 11 55 7 1)) (n := 1) (s := 4) M11L55G7H1J4 (rangeStep (f := (check10ForLg1g9g2 11 55 7 1)) (n := 0) (s := 5) M11L55G7H1J5 (rangeEnd (check10ForLg1g9g2 11 55 7 1) 6)))))
private theorem M11L55G7H2J1 : (check10ForLg1g9g2 11 55 7 2) 1 = true := by decide +kernel
private theorem M11L55G7H2J2 : (check10ForLg1g9g2 11 55 7 2) 2 = true := by decide +kernel
theorem M11L55G7H2 : check10ForLg1g9 11 55 7 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 7 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 7 2)) (n := 1) (s := 1) M11L55G7H2J1 (rangeStep (f := (check10ForLg1g9g2 11 55 7 2)) (n := 0) (s := 2) M11L55G7H2J2 (rangeEnd (check10ForLg1g9g2 11 55 7 2) 3))
theorem M11L55G7_ok : allRange 1 2 (check10ForLg1g9 11 55 7) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 11 55 7) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 7)) (n := 1) (s := 1) M11L55G7H1 (rangeStep (f := (check10ForLg1g9 11 55 7)) (n := 0) (s := 2) M11L55G7H2 (rangeEnd (check10ForLg1g9 11 55 7) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L55G8H1J1 : (check10ForLg1g9g2 11 55 8 1) 1 = true := by decide +kernel
private theorem M11L55G8H1J2 : (check10ForLg1g9g2 11 55 8 1) 2 = true := by decide +kernel
theorem M11L55G8H1 : check10ForLg1g9 11 55 8 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 55 8 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 55 8 1)) (n := 1) (s := 1) M11L55G8H1J1 (rangeStep (f := (check10ForLg1g9g2 11 55 8 1)) (n := 0) (s := 2) M11L55G8H1J2 (rangeEnd (check10ForLg1g9g2 11 55 8 1) 3))
theorem M11L55G8_ok : allRange 1 1 (check10ForLg1g9 11 55 8) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 11 55 8) = true
  exact rangeStep (f := (check10ForLg1g9 11 55 8)) (n := 0) (s := 1) M11L55G8H1 (rangeEnd (check10ForLg1g9 11 55 8) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L56G1H1 : check10ForLg1g9 11 56 1 1 = true := by decide +kernel
theorem M11L56G1H2 : check10ForLg1g9 11 56 1 2 = true := by decide +kernel
theorem M11L56G1H3 : check10ForLg1g9 11 56 1 3 = true := by decide +kernel
theorem M11L56G1H4 : check10ForLg1g9 11 56 1 4 = true := by decide +kernel
theorem M11L56G1H5 : check10ForLg1g9 11 56 1 5 = true := by decide +kernel
theorem M11L56G1H6 : check10ForLg1g9 11 56 1 6 = true := by decide +kernel
theorem M11L56G1H7 : check10ForLg1g9 11 56 1 7 = true := by decide +kernel
theorem M11L56G1H8 : check10ForLg1g9 11 56 1 8 = true := by decide +kernel
theorem M11L56G1H9 : check10ForLg1g9 11 56 1 9 = true := by decide +kernel
theorem M11L56G1H10 : check10ForLg1g9 11 56 1 10 = true := by decide +kernel
theorem M11L56G1_ok : allRange 1 10 (check10ForLg1g9 11 56 1) = true := by
  change allRangeGo 10 1 (check10ForLg1g9 11 56 1) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 9) (s := 1) M11L56G1H1 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 8) (s := 2) M11L56G1H2 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 7) (s := 3) M11L56G1H3 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 6) (s := 4) M11L56G1H4 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 5) (s := 5) M11L56G1H5 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 4) (s := 6) M11L56G1H6 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 3) (s := 7) M11L56G1H7 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 2) (s := 8) M11L56G1H8 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 1) (s := 9) M11L56G1H9 (rangeStep (f := (check10ForLg1g9 11 56 1)) (n := 0) (s := 10) M11L56G1H10 (rangeEnd (check10ForLg1g9 11 56 1) 11))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G10H1J1 : (check10ForLg1g9g2 11 56 10 1) 1 = true := by decide +kernel
private theorem M11L56G10H1J2 : (check10ForLg1g9g2 11 56 10 1) 2 = true := by decide +kernel
theorem M11L56G10H1 : check10ForLg1g9 11 56 10 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 10 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 10 1)) (n := 1) (s := 1) M11L56G10H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 10 1)) (n := 0) (s := 2) M11L56G10H1J2 (rangeEnd (check10ForLg1g9g2 11 56 10 1) 3))
theorem M11L56G10_ok : allRange 1 1 (check10ForLg1g9 11 56 10) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 11 56 10) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 10)) (n := 0) (s := 1) M11L56G10H1 (rangeEnd (check10ForLg1g9 11 56 10) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L56G2H1 : check10ForLg1g9 11 56 2 1 = true := by decide +kernel
theorem M11L56G2H2 : check10ForLg1g9 11 56 2 2 = true := by decide +kernel
theorem M11L56G2H3 : check10ForLg1g9 11 56 2 3 = true := by decide +kernel
theorem M11L56G2H4 : check10ForLg1g9 11 56 2 4 = true := by decide +kernel
theorem M11L56G2H5 : check10ForLg1g9 11 56 2 5 = true := by decide +kernel
theorem M11L56G2H6 : check10ForLg1g9 11 56 2 6 = true := by decide +kernel
theorem M11L56G2H7 : check10ForLg1g9 11 56 2 7 = true := by decide +kernel
theorem M11L56G2H8 : check10ForLg1g9 11 56 2 8 = true := by decide +kernel
theorem M11L56G2H9 : check10ForLg1g9 11 56 2 9 = true := by decide +kernel
theorem M11L56G2_ok : allRange 1 9 (check10ForLg1g9 11 56 2) = true := by
  change allRangeGo 9 1 (check10ForLg1g9 11 56 2) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 8) (s := 1) M11L56G2H1 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 7) (s := 2) M11L56G2H2 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 6) (s := 3) M11L56G2H3 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 5) (s := 4) M11L56G2H4 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 4) (s := 5) M11L56G2H5 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 3) (s := 6) M11L56G2H6 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 2) (s := 7) M11L56G2H7 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 1) (s := 8) M11L56G2H8 (rangeStep (f := (check10ForLg1g9 11 56 2)) (n := 0) (s := 9) M11L56G2H9 (rangeEnd (check10ForLg1g9 11 56 2) 10)))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G3H1J1 : (check10ForLg1g9g2 11 56 3 1) 1 = true := by decide +kernel
private theorem M11L56G3H1J2 : (check10ForLg1g9g2 11 56 3 1) 2 = true := by decide +kernel
private theorem M11L56G3H1J3 : (check10ForLg1g9g2 11 56 3 1) 3 = true := by decide +kernel
private theorem M11L56G3H1J4 : (check10ForLg1g9g2 11 56 3 1) 4 = true := by decide +kernel
private theorem M11L56G3H1J5 : (check10ForLg1g9g2 11 56 3 1) 5 = true := by decide +kernel
private theorem M11L56G3H1J6 : (check10ForLg1g9g2 11 56 3 1) 6 = true := by decide +kernel
private theorem M11L56G3H1J7 : (check10ForLg1g9g2 11 56 3 1) 7 = true := by decide +kernel
private theorem M11L56G3H1J8 : (check10ForLg1g9g2 11 56 3 1) 8 = true := by decide +kernel
private theorem M11L56G3H1J9 : (check10ForLg1g9g2 11 56 3 1) 9 = true := by decide +kernel
private theorem M11L56G3H1J10 : (check10ForLg1g9g2 11 56 3 1) 10 = true := by decide +kernel
private theorem M11L56G3H1J11 : (check10ForLg1g9g2 11 56 3 1) 11 = true := by decide +kernel
private theorem M11L56G3H1J12 : (check10ForLg1g9g2 11 56 3 1) 12 = true := by decide +kernel
private theorem M11L56G3H1J13 : (check10ForLg1g9g2 11 56 3 1) 13 = true := by decide +kernel
private theorem M11L56G3H1J14 : (check10ForLg1g9g2 11 56 3 1) 14 = true := by decide +kernel
private theorem M11L56G3H1J15 : (check10ForLg1g9g2 11 56 3 1) 15 = true := by decide +kernel
private theorem M11L56G3H1J16 : (check10ForLg1g9g2 11 56 3 1) 16 = true := by decide +kernel
private theorem M11L56G3H1J17 : (check10ForLg1g9g2 11 56 3 1) 17 = true := by decide +kernel
private theorem M11L56G3H1J18 : (check10ForLg1g9g2 11 56 3 1) 18 = true := by decide +kernel
private theorem M11L56G3H1J19 : (check10ForLg1g9g2 11 56 3 1) 19 = true := by decide +kernel
private theorem M11L56G3H1J20 : (check10ForLg1g9g2 11 56 3 1) 20 = true := by decide +kernel
private theorem M11L56G3H1J21 : (check10ForLg1g9g2 11 56 3 1) 21 = true := by decide +kernel
private theorem M11L56G3H1J22 : (check10ForLg1g9g2 11 56 3 1) 22 = true := by decide +kernel
private theorem M11L56G3H1J23 : (check10ForLg1g9g2 11 56 3 1) 23 = true := by decide +kernel
theorem M11L56G3H1 : check10ForLg1g9 11 56 3 1 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 56 3 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 22) (s := 1) M11L56G3H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 21) (s := 2) M11L56G3H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 20) (s := 3) M11L56G3H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 19) (s := 4) M11L56G3H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 18) (s := 5) M11L56G3H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 17) (s := 6) M11L56G3H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 16) (s := 7) M11L56G3H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 15) (s := 8) M11L56G3H1J8 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 14) (s := 9) M11L56G3H1J9 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 13) (s := 10) M11L56G3H1J10 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 12) (s := 11) M11L56G3H1J11 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 11) (s := 12) M11L56G3H1J12 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 10) (s := 13) M11L56G3H1J13 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 9) (s := 14) M11L56G3H1J14 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 8) (s := 15) M11L56G3H1J15 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 7) (s := 16) M11L56G3H1J16 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 6) (s := 17) M11L56G3H1J17 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 5) (s := 18) M11L56G3H1J18 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 4) (s := 19) M11L56G3H1J19 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 3) (s := 20) M11L56G3H1J20 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 2) (s := 21) M11L56G3H1J21 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 1) (s := 22) M11L56G3H1J22 (rangeStep (f := (check10ForLg1g9g2 11 56 3 1)) (n := 0) (s := 23) M11L56G3H1J23 (rangeEnd (check10ForLg1g9g2 11 56 3 1) 24)))))))))))))))))))))))
private theorem M11L56G3H2J1 : (check10ForLg1g9g2 11 56 3 2) 1 = true := by decide +kernel
private theorem M11L56G3H2J2 : (check10ForLg1g9g2 11 56 3 2) 2 = true := by decide +kernel
private theorem M11L56G3H2J3 : (check10ForLg1g9g2 11 56 3 2) 3 = true := by decide +kernel
private theorem M11L56G3H2J4 : (check10ForLg1g9g2 11 56 3 2) 4 = true := by decide +kernel
private theorem M11L56G3H2J5 : (check10ForLg1g9g2 11 56 3 2) 5 = true := by decide +kernel
private theorem M11L56G3H2J6 : (check10ForLg1g9g2 11 56 3 2) 6 = true := by decide +kernel
private theorem M11L56G3H2J7 : (check10ForLg1g9g2 11 56 3 2) 7 = true := by decide +kernel
private theorem M11L56G3H2J8 : (check10ForLg1g9g2 11 56 3 2) 8 = true := by decide +kernel
private theorem M11L56G3H2J9 : (check10ForLg1g9g2 11 56 3 2) 9 = true := by decide +kernel
private theorem M11L56G3H2J10 : (check10ForLg1g9g2 11 56 3 2) 10 = true := by decide +kernel
private theorem M11L56G3H2J11 : (check10ForLg1g9g2 11 56 3 2) 11 = true := by decide +kernel
private theorem M11L56G3H2J12 : (check10ForLg1g9g2 11 56 3 2) 12 = true := by decide +kernel
private theorem M11L56G3H2J13 : (check10ForLg1g9g2 11 56 3 2) 13 = true := by decide +kernel
private theorem M11L56G3H2J14 : (check10ForLg1g9g2 11 56 3 2) 14 = true := by decide +kernel
private theorem M11L56G3H2J15 : (check10ForLg1g9g2 11 56 3 2) 15 = true := by decide +kernel
private theorem M11L56G3H2J16 : (check10ForLg1g9g2 11 56 3 2) 16 = true := by decide +kernel
private theorem M11L56G3H2J17 : (check10ForLg1g9g2 11 56 3 2) 17 = true := by decide +kernel
private theorem M11L56G3H2J18 : (check10ForLg1g9g2 11 56 3 2) 18 = true := by decide +kernel
private theorem M11L56G3H2J19 : (check10ForLg1g9g2 11 56 3 2) 19 = true := by decide +kernel
private theorem M11L56G3H2J20 : (check10ForLg1g9g2 11 56 3 2) 20 = true := by decide +kernel
theorem M11L56G3H2 : check10ForLg1g9 11 56 3 2 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 56 3 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 19) (s := 1) M11L56G3H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 18) (s := 2) M11L56G3H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 17) (s := 3) M11L56G3H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 16) (s := 4) M11L56G3H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 15) (s := 5) M11L56G3H2J5 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 14) (s := 6) M11L56G3H2J6 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 13) (s := 7) M11L56G3H2J7 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 12) (s := 8) M11L56G3H2J8 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 11) (s := 9) M11L56G3H2J9 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 10) (s := 10) M11L56G3H2J10 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 9) (s := 11) M11L56G3H2J11 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 8) (s := 12) M11L56G3H2J12 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 7) (s := 13) M11L56G3H2J13 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 6) (s := 14) M11L56G3H2J14 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 5) (s := 15) M11L56G3H2J15 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 4) (s := 16) M11L56G3H2J16 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 3) (s := 17) M11L56G3H2J17 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 2) (s := 18) M11L56G3H2J18 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 1) (s := 19) M11L56G3H2J19 (rangeStep (f := (check10ForLg1g9g2 11 56 3 2)) (n := 0) (s := 20) M11L56G3H2J20 (rangeEnd (check10ForLg1g9g2 11 56 3 2) 21))))))))))))))))))))
theorem M11L56G3H3 : check10ForLg1g9 11 56 3 3 = true := by decide +kernel
private theorem M11L56G3H4J1 : (check10ForLg1g9g2 11 56 3 4) 1 = true := by decide +kernel
private theorem M11L56G3H4J2 : (check10ForLg1g9g2 11 56 3 4) 2 = true := by decide +kernel
private theorem M11L56G3H4J3 : (check10ForLg1g9g2 11 56 3 4) 3 = true := by decide +kernel
private theorem M11L56G3H4J4 : (check10ForLg1g9g2 11 56 3 4) 4 = true := by decide +kernel
private theorem M11L56G3H4J5 : (check10ForLg1g9g2 11 56 3 4) 5 = true := by decide +kernel
private theorem M11L56G3H4J6 : (check10ForLg1g9g2 11 56 3 4) 6 = true := by decide +kernel
private theorem M11L56G3H4J7 : (check10ForLg1g9g2 11 56 3 4) 7 = true := by decide +kernel
private theorem M11L56G3H4J8 : (check10ForLg1g9g2 11 56 3 4) 8 = true := by decide +kernel
private theorem M11L56G3H4J9 : (check10ForLg1g9g2 11 56 3 4) 9 = true := by decide +kernel
private theorem M11L56G3H4J10 : (check10ForLg1g9g2 11 56 3 4) 10 = true := by decide +kernel
private theorem M11L56G3H4J11 : (check10ForLg1g9g2 11 56 3 4) 11 = true := by decide +kernel
private theorem M11L56G3H4J12 : (check10ForLg1g9g2 11 56 3 4) 12 = true := by decide +kernel
private theorem M11L56G3H4J13 : (check10ForLg1g9g2 11 56 3 4) 13 = true := by decide +kernel
private theorem M11L56G3H4J14 : (check10ForLg1g9g2 11 56 3 4) 14 = true := by decide +kernel
theorem M11L56G3H4 : check10ForLg1g9 11 56 3 4 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 56 3 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 13) (s := 1) M11L56G3H4J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 12) (s := 2) M11L56G3H4J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 11) (s := 3) M11L56G3H4J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 10) (s := 4) M11L56G3H4J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 9) (s := 5) M11L56G3H4J5 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 8) (s := 6) M11L56G3H4J6 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 7) (s := 7) M11L56G3H4J7 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 6) (s := 8) M11L56G3H4J8 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 5) (s := 9) M11L56G3H4J9 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 4) (s := 10) M11L56G3H4J10 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 3) (s := 11) M11L56G3H4J11 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 2) (s := 12) M11L56G3H4J12 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 1) (s := 13) M11L56G3H4J13 (rangeStep (f := (check10ForLg1g9g2 11 56 3 4)) (n := 0) (s := 14) M11L56G3H4J14 (rangeEnd (check10ForLg1g9g2 11 56 3 4) 15))))))))))))))
private theorem M11L56G3H5J1 : (check10ForLg1g9g2 11 56 3 5) 1 = true := by decide +kernel
private theorem M11L56G3H5J2 : (check10ForLg1g9g2 11 56 3 5) 2 = true := by decide +kernel
private theorem M11L56G3H5J3 : (check10ForLg1g9g2 11 56 3 5) 3 = true := by decide +kernel
private theorem M11L56G3H5J4 : (check10ForLg1g9g2 11 56 3 5) 4 = true := by decide +kernel
private theorem M11L56G3H5J5 : (check10ForLg1g9g2 11 56 3 5) 5 = true := by decide +kernel
private theorem M11L56G3H5J6 : (check10ForLg1g9g2 11 56 3 5) 6 = true := by decide +kernel
private theorem M11L56G3H5J7 : (check10ForLg1g9g2 11 56 3 5) 7 = true := by decide +kernel
private theorem M11L56G3H5J8 : (check10ForLg1g9g2 11 56 3 5) 8 = true := by decide +kernel
private theorem M11L56G3H5J9 : (check10ForLg1g9g2 11 56 3 5) 9 = true := by decide +kernel
private theorem M11L56G3H5J10 : (check10ForLg1g9g2 11 56 3 5) 10 = true := by decide +kernel
private theorem M11L56G3H5J11 : (check10ForLg1g9g2 11 56 3 5) 11 = true := by decide +kernel
theorem M11L56G3H5 : check10ForLg1g9 11 56 3 5 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 56 3 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 10) (s := 1) M11L56G3H5J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 9) (s := 2) M11L56G3H5J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 8) (s := 3) M11L56G3H5J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 7) (s := 4) M11L56G3H5J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 6) (s := 5) M11L56G3H5J5 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 5) (s := 6) M11L56G3H5J6 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 4) (s := 7) M11L56G3H5J7 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 3) (s := 8) M11L56G3H5J8 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 2) (s := 9) M11L56G3H5J9 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 1) (s := 10) M11L56G3H5J10 (rangeStep (f := (check10ForLg1g9g2 11 56 3 5)) (n := 0) (s := 11) M11L56G3H5J11 (rangeEnd (check10ForLg1g9g2 11 56 3 5) 12)))))))))))
private theorem M11L56G3H6J1 : (check10ForLg1g9g2 11 56 3 6) 1 = true := by decide +kernel
private theorem M11L56G3H6J2 : (check10ForLg1g9g2 11 56 3 6) 2 = true := by decide +kernel
private theorem M11L56G3H6J3 : (check10ForLg1g9g2 11 56 3 6) 3 = true := by decide +kernel
private theorem M11L56G3H6J4 : (check10ForLg1g9g2 11 56 3 6) 4 = true := by decide +kernel
private theorem M11L56G3H6J5 : (check10ForLg1g9g2 11 56 3 6) 5 = true := by decide +kernel
private theorem M11L56G3H6J6 : (check10ForLg1g9g2 11 56 3 6) 6 = true := by decide +kernel
private theorem M11L56G3H6J7 : (check10ForLg1g9g2 11 56 3 6) 7 = true := by decide +kernel
private theorem M11L56G3H6J8 : (check10ForLg1g9g2 11 56 3 6) 8 = true := by decide +kernel
theorem M11L56G3H6 : check10ForLg1g9 11 56 3 6 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 3 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 7) (s := 1) M11L56G3H6J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 6) (s := 2) M11L56G3H6J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 5) (s := 3) M11L56G3H6J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 4) (s := 4) M11L56G3H6J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 3) (s := 5) M11L56G3H6J5 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 2) (s := 6) M11L56G3H6J6 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 1) (s := 7) M11L56G3H6J7 (rangeStep (f := (check10ForLg1g9g2 11 56 3 6)) (n := 0) (s := 8) M11L56G3H6J8 (rangeEnd (check10ForLg1g9g2 11 56 3 6) 9))))))))
private theorem M11L56G3H7J1 : (check10ForLg1g9g2 11 56 3 7) 1 = true := by decide +kernel
private theorem M11L56G3H7J2 : (check10ForLg1g9g2 11 56 3 7) 2 = true := by decide +kernel
private theorem M11L56G3H7J3 : (check10ForLg1g9g2 11 56 3 7) 3 = true := by decide +kernel
private theorem M11L56G3H7J4 : (check10ForLg1g9g2 11 56 3 7) 4 = true := by decide +kernel
private theorem M11L56G3H7J5 : (check10ForLg1g9g2 11 56 3 7) 5 = true := by decide +kernel
theorem M11L56G3H7 : check10ForLg1g9 11 56 3 7 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 3 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 7)) (n := 4) (s := 1) M11L56G3H7J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 7)) (n := 3) (s := 2) M11L56G3H7J2 (rangeStep (f := (check10ForLg1g9g2 11 56 3 7)) (n := 2) (s := 3) M11L56G3H7J3 (rangeStep (f := (check10ForLg1g9g2 11 56 3 7)) (n := 1) (s := 4) M11L56G3H7J4 (rangeStep (f := (check10ForLg1g9g2 11 56 3 7)) (n := 0) (s := 5) M11L56G3H7J5 (rangeEnd (check10ForLg1g9g2 11 56 3 7) 6)))))
private theorem M11L56G3H8J1 : (check10ForLg1g9g2 11 56 3 8) 1 = true := by decide +kernel
private theorem M11L56G3H8J2 : (check10ForLg1g9g2 11 56 3 8) 2 = true := by decide +kernel
theorem M11L56G3H8 : check10ForLg1g9 11 56 3 8 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 3 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 3 8)) (n := 1) (s := 1) M11L56G3H8J1 (rangeStep (f := (check10ForLg1g9g2 11 56 3 8)) (n := 0) (s := 2) M11L56G3H8J2 (rangeEnd (check10ForLg1g9g2 11 56 3 8) 3))
theorem M11L56G3_ok : allRange 1 8 (check10ForLg1g9 11 56 3) = true := by
  change allRangeGo 8 1 (check10ForLg1g9 11 56 3) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 7) (s := 1) M11L56G3H1 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 6) (s := 2) M11L56G3H2 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 5) (s := 3) M11L56G3H3 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 4) (s := 4) M11L56G3H4 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 3) (s := 5) M11L56G3H5 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 2) (s := 6) M11L56G3H6 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 1) (s := 7) M11L56G3H7 (rangeStep (f := (check10ForLg1g9 11 56 3)) (n := 0) (s := 8) M11L56G3H8 (rangeEnd (check10ForLg1g9 11 56 3) 9))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G4H1J1 : (check10ForLg1g9g2 11 56 4 1) 1 = true := by decide +kernel
private theorem M11L56G4H1J2 : (check10ForLg1g9g2 11 56 4 1) 2 = true := by decide +kernel
private theorem M11L56G4H1J3 : (check10ForLg1g9g2 11 56 4 1) 3 = true := by decide +kernel
private theorem M11L56G4H1J4 : (check10ForLg1g9g2 11 56 4 1) 4 = true := by decide +kernel
private theorem M11L56G4H1J5 : (check10ForLg1g9g2 11 56 4 1) 5 = true := by decide +kernel
private theorem M11L56G4H1J6 : (check10ForLg1g9g2 11 56 4 1) 6 = true := by decide +kernel
private theorem M11L56G4H1J7 : (check10ForLg1g9g2 11 56 4 1) 7 = true := by decide +kernel
private theorem M11L56G4H1J8 : (check10ForLg1g9g2 11 56 4 1) 8 = true := by decide +kernel
private theorem M11L56G4H1J9 : (check10ForLg1g9g2 11 56 4 1) 9 = true := by decide +kernel
private theorem M11L56G4H1J10 : (check10ForLg1g9g2 11 56 4 1) 10 = true := by decide +kernel
private theorem M11L56G4H1J11 : (check10ForLg1g9g2 11 56 4 1) 11 = true := by decide +kernel
private theorem M11L56G4H1J12 : (check10ForLg1g9g2 11 56 4 1) 12 = true := by decide +kernel
private theorem M11L56G4H1J13 : (check10ForLg1g9g2 11 56 4 1) 13 = true := by decide +kernel
private theorem M11L56G4H1J14 : (check10ForLg1g9g2 11 56 4 1) 14 = true := by decide +kernel
private theorem M11L56G4H1J15 : (check10ForLg1g9g2 11 56 4 1) 15 = true := by decide +kernel
private theorem M11L56G4H1J16 : (check10ForLg1g9g2 11 56 4 1) 16 = true := by decide +kernel
private theorem M11L56G4H1J17 : (check10ForLg1g9g2 11 56 4 1) 17 = true := by decide +kernel
private theorem M11L56G4H1J18 : (check10ForLg1g9g2 11 56 4 1) 18 = true := by decide +kernel
private theorem M11L56G4H1J19 : (check10ForLg1g9g2 11 56 4 1) 19 = true := by decide +kernel
private theorem M11L56G4H1J20 : (check10ForLg1g9g2 11 56 4 1) 20 = true := by decide +kernel
theorem M11L56G4H1 : check10ForLg1g9 11 56 4 1 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 56 4 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 19) (s := 1) M11L56G4H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 18) (s := 2) M11L56G4H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 17) (s := 3) M11L56G4H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 16) (s := 4) M11L56G4H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 15) (s := 5) M11L56G4H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 14) (s := 6) M11L56G4H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 13) (s := 7) M11L56G4H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 12) (s := 8) M11L56G4H1J8 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 11) (s := 9) M11L56G4H1J9 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 10) (s := 10) M11L56G4H1J10 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 9) (s := 11) M11L56G4H1J11 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 8) (s := 12) M11L56G4H1J12 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 7) (s := 13) M11L56G4H1J13 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 6) (s := 14) M11L56G4H1J14 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 5) (s := 15) M11L56G4H1J15 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 4) (s := 16) M11L56G4H1J16 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 3) (s := 17) M11L56G4H1J17 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 2) (s := 18) M11L56G4H1J18 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 1) (s := 19) M11L56G4H1J19 (rangeStep (f := (check10ForLg1g9g2 11 56 4 1)) (n := 0) (s := 20) M11L56G4H1J20 (rangeEnd (check10ForLg1g9g2 11 56 4 1) 21))))))))))))))))))))
private theorem M11L56G4H2J1 : (check10ForLg1g9g2 11 56 4 2) 1 = true := by decide +kernel
private theorem M11L56G4H2J2 : (check10ForLg1g9g2 11 56 4 2) 2 = true := by decide +kernel
private theorem M11L56G4H2J3 : (check10ForLg1g9g2 11 56 4 2) 3 = true := by decide +kernel
private theorem M11L56G4H2J4 : (check10ForLg1g9g2 11 56 4 2) 4 = true := by decide +kernel
private theorem M11L56G4H2J5 : (check10ForLg1g9g2 11 56 4 2) 5 = true := by decide +kernel
private theorem M11L56G4H2J6 : (check10ForLg1g9g2 11 56 4 2) 6 = true := by decide +kernel
private theorem M11L56G4H2J7 : (check10ForLg1g9g2 11 56 4 2) 7 = true := by decide +kernel
private theorem M11L56G4H2J8 : (check10ForLg1g9g2 11 56 4 2) 8 = true := by decide +kernel
private theorem M11L56G4H2J9 : (check10ForLg1g9g2 11 56 4 2) 9 = true := by decide +kernel
private theorem M11L56G4H2J10 : (check10ForLg1g9g2 11 56 4 2) 10 = true := by decide +kernel
private theorem M11L56G4H2J11 : (check10ForLg1g9g2 11 56 4 2) 11 = true := by decide +kernel
private theorem M11L56G4H2J12 : (check10ForLg1g9g2 11 56 4 2) 12 = true := by decide +kernel
private theorem M11L56G4H2J13 : (check10ForLg1g9g2 11 56 4 2) 13 = true := by decide +kernel
private theorem M11L56G4H2J14 : (check10ForLg1g9g2 11 56 4 2) 14 = true := by decide +kernel
private theorem M11L56G4H2J15 : (check10ForLg1g9g2 11 56 4 2) 15 = true := by decide +kernel
private theorem M11L56G4H2J16 : (check10ForLg1g9g2 11 56 4 2) 16 = true := by decide +kernel
private theorem M11L56G4H2J17 : (check10ForLg1g9g2 11 56 4 2) 17 = true := by decide +kernel
theorem M11L56G4H2 : check10ForLg1g9 11 56 4 2 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 56 4 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 16) (s := 1) M11L56G4H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 15) (s := 2) M11L56G4H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 14) (s := 3) M11L56G4H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 13) (s := 4) M11L56G4H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 12) (s := 5) M11L56G4H2J5 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 11) (s := 6) M11L56G4H2J6 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 10) (s := 7) M11L56G4H2J7 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 9) (s := 8) M11L56G4H2J8 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 8) (s := 9) M11L56G4H2J9 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 7) (s := 10) M11L56G4H2J10 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 6) (s := 11) M11L56G4H2J11 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 5) (s := 12) M11L56G4H2J12 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 4) (s := 13) M11L56G4H2J13 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 3) (s := 14) M11L56G4H2J14 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 2) (s := 15) M11L56G4H2J15 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 1) (s := 16) M11L56G4H2J16 (rangeStep (f := (check10ForLg1g9g2 11 56 4 2)) (n := 0) (s := 17) M11L56G4H2J17 (rangeEnd (check10ForLg1g9g2 11 56 4 2) 18)))))))))))))))))
private theorem M11L56G4H3J1 : (check10ForLg1g9g2 11 56 4 3) 1 = true := by decide +kernel
private theorem M11L56G4H3J2 : (check10ForLg1g9g2 11 56 4 3) 2 = true := by decide +kernel
private theorem M11L56G4H3J3 : (check10ForLg1g9g2 11 56 4 3) 3 = true := by decide +kernel
private theorem M11L56G4H3J4 : (check10ForLg1g9g2 11 56 4 3) 4 = true := by decide +kernel
private theorem M11L56G4H3J5 : (check10ForLg1g9g2 11 56 4 3) 5 = true := by decide +kernel
private theorem M11L56G4H3J6 : (check10ForLg1g9g2 11 56 4 3) 6 = true := by decide +kernel
private theorem M11L56G4H3J7 : (check10ForLg1g9g2 11 56 4 3) 7 = true := by decide +kernel
private theorem M11L56G4H3J8 : (check10ForLg1g9g2 11 56 4 3) 8 = true := by decide +kernel
private theorem M11L56G4H3J9 : (check10ForLg1g9g2 11 56 4 3) 9 = true := by decide +kernel
private theorem M11L56G4H3J10 : (check10ForLg1g9g2 11 56 4 3) 10 = true := by decide +kernel
private theorem M11L56G4H3J11 : (check10ForLg1g9g2 11 56 4 3) 11 = true := by decide +kernel
private theorem M11L56G4H3J12 : (check10ForLg1g9g2 11 56 4 3) 12 = true := by decide +kernel
private theorem M11L56G4H3J13 : (check10ForLg1g9g2 11 56 4 3) 13 = true := by decide +kernel
private theorem M11L56G4H3J14 : (check10ForLg1g9g2 11 56 4 3) 14 = true := by decide +kernel
theorem M11L56G4H3 : check10ForLg1g9 11 56 4 3 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 56 4 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 13) (s := 1) M11L56G4H3J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 12) (s := 2) M11L56G4H3J2 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 11) (s := 3) M11L56G4H3J3 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 10) (s := 4) M11L56G4H3J4 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 9) (s := 5) M11L56G4H3J5 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 8) (s := 6) M11L56G4H3J6 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 7) (s := 7) M11L56G4H3J7 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 6) (s := 8) M11L56G4H3J8 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 5) (s := 9) M11L56G4H3J9 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 4) (s := 10) M11L56G4H3J10 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 3) (s := 11) M11L56G4H3J11 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 2) (s := 12) M11L56G4H3J12 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 1) (s := 13) M11L56G4H3J13 (rangeStep (f := (check10ForLg1g9g2 11 56 4 3)) (n := 0) (s := 14) M11L56G4H3J14 (rangeEnd (check10ForLg1g9g2 11 56 4 3) 15))))))))))))))
theorem M11L56G4H4 : check10ForLg1g9 11 56 4 4 = true := by decide +kernel
private theorem M11L56G4H5J1 : (check10ForLg1g9g2 11 56 4 5) 1 = true := by decide +kernel
private theorem M11L56G4H5J2 : (check10ForLg1g9g2 11 56 4 5) 2 = true := by decide +kernel
private theorem M11L56G4H5J3 : (check10ForLg1g9g2 11 56 4 5) 3 = true := by decide +kernel
private theorem M11L56G4H5J4 : (check10ForLg1g9g2 11 56 4 5) 4 = true := by decide +kernel
private theorem M11L56G4H5J5 : (check10ForLg1g9g2 11 56 4 5) 5 = true := by decide +kernel
private theorem M11L56G4H5J6 : (check10ForLg1g9g2 11 56 4 5) 6 = true := by decide +kernel
private theorem M11L56G4H5J7 : (check10ForLg1g9g2 11 56 4 5) 7 = true := by decide +kernel
private theorem M11L56G4H5J8 : (check10ForLg1g9g2 11 56 4 5) 8 = true := by decide +kernel
theorem M11L56G4H5 : check10ForLg1g9 11 56 4 5 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 4 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 7) (s := 1) M11L56G4H5J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 6) (s := 2) M11L56G4H5J2 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 5) (s := 3) M11L56G4H5J3 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 4) (s := 4) M11L56G4H5J4 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 3) (s := 5) M11L56G4H5J5 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 2) (s := 6) M11L56G4H5J6 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 1) (s := 7) M11L56G4H5J7 (rangeStep (f := (check10ForLg1g9g2 11 56 4 5)) (n := 0) (s := 8) M11L56G4H5J8 (rangeEnd (check10ForLg1g9g2 11 56 4 5) 9))))))))
private theorem M11L56G4H6J1 : (check10ForLg1g9g2 11 56 4 6) 1 = true := by decide +kernel
private theorem M11L56G4H6J2 : (check10ForLg1g9g2 11 56 4 6) 2 = true := by decide +kernel
private theorem M11L56G4H6J3 : (check10ForLg1g9g2 11 56 4 6) 3 = true := by decide +kernel
private theorem M11L56G4H6J4 : (check10ForLg1g9g2 11 56 4 6) 4 = true := by decide +kernel
private theorem M11L56G4H6J5 : (check10ForLg1g9g2 11 56 4 6) 5 = true := by decide +kernel
theorem M11L56G4H6 : check10ForLg1g9 11 56 4 6 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 4 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 6)) (n := 4) (s := 1) M11L56G4H6J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 6)) (n := 3) (s := 2) M11L56G4H6J2 (rangeStep (f := (check10ForLg1g9g2 11 56 4 6)) (n := 2) (s := 3) M11L56G4H6J3 (rangeStep (f := (check10ForLg1g9g2 11 56 4 6)) (n := 1) (s := 4) M11L56G4H6J4 (rangeStep (f := (check10ForLg1g9g2 11 56 4 6)) (n := 0) (s := 5) M11L56G4H6J5 (rangeEnd (check10ForLg1g9g2 11 56 4 6) 6)))))
private theorem M11L56G4H7J1 : (check10ForLg1g9g2 11 56 4 7) 1 = true := by decide +kernel
private theorem M11L56G4H7J2 : (check10ForLg1g9g2 11 56 4 7) 2 = true := by decide +kernel
theorem M11L56G4H7 : check10ForLg1g9 11 56 4 7 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 4 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 4 7)) (n := 1) (s := 1) M11L56G4H7J1 (rangeStep (f := (check10ForLg1g9g2 11 56 4 7)) (n := 0) (s := 2) M11L56G4H7J2 (rangeEnd (check10ForLg1g9g2 11 56 4 7) 3))
theorem M11L56G4_ok : allRange 1 7 (check10ForLg1g9 11 56 4) = true := by
  change allRangeGo 7 1 (check10ForLg1g9 11 56 4) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 6) (s := 1) M11L56G4H1 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 5) (s := 2) M11L56G4H2 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 4) (s := 3) M11L56G4H3 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 3) (s := 4) M11L56G4H4 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 2) (s := 5) M11L56G4H5 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 1) (s := 6) M11L56G4H6 (rangeStep (f := (check10ForLg1g9 11 56 4)) (n := 0) (s := 7) M11L56G4H7 (rangeEnd (check10ForLg1g9 11 56 4) 8)))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G5H1J1 : (check10ForLg1g9g2 11 56 5 1) 1 = true := by decide +kernel
private theorem M11L56G5H1J2 : (check10ForLg1g9g2 11 56 5 1) 2 = true := by decide +kernel
private theorem M11L56G5H1J3 : (check10ForLg1g9g2 11 56 5 1) 3 = true := by decide +kernel
private theorem M11L56G5H1J4 : (check10ForLg1g9g2 11 56 5 1) 4 = true := by decide +kernel
private theorem M11L56G5H1J5 : (check10ForLg1g9g2 11 56 5 1) 5 = true := by decide +kernel
private theorem M11L56G5H1J6 : (check10ForLg1g9g2 11 56 5 1) 6 = true := by decide +kernel
private theorem M11L56G5H1J7 : (check10ForLg1g9g2 11 56 5 1) 7 = true := by decide +kernel
private theorem M11L56G5H1J8 : (check10ForLg1g9g2 11 56 5 1) 8 = true := by decide +kernel
private theorem M11L56G5H1J9 : (check10ForLg1g9g2 11 56 5 1) 9 = true := by decide +kernel
private theorem M11L56G5H1J10 : (check10ForLg1g9g2 11 56 5 1) 10 = true := by decide +kernel
private theorem M11L56G5H1J11 : (check10ForLg1g9g2 11 56 5 1) 11 = true := by decide +kernel
private theorem M11L56G5H1J12 : (check10ForLg1g9g2 11 56 5 1) 12 = true := by decide +kernel
private theorem M11L56G5H1J13 : (check10ForLg1g9g2 11 56 5 1) 13 = true := by decide +kernel
private theorem M11L56G5H1J14 : (check10ForLg1g9g2 11 56 5 1) 14 = true := by decide +kernel
private theorem M11L56G5H1J15 : (check10ForLg1g9g2 11 56 5 1) 15 = true := by decide +kernel
private theorem M11L56G5H1J16 : (check10ForLg1g9g2 11 56 5 1) 16 = true := by decide +kernel
private theorem M11L56G5H1J17 : (check10ForLg1g9g2 11 56 5 1) 17 = true := by decide +kernel
theorem M11L56G5H1 : check10ForLg1g9 11 56 5 1 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 56 5 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 16) (s := 1) M11L56G5H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 15) (s := 2) M11L56G5H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 14) (s := 3) M11L56G5H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 13) (s := 4) M11L56G5H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 12) (s := 5) M11L56G5H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 11) (s := 6) M11L56G5H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 10) (s := 7) M11L56G5H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 9) (s := 8) M11L56G5H1J8 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 8) (s := 9) M11L56G5H1J9 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 7) (s := 10) M11L56G5H1J10 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 6) (s := 11) M11L56G5H1J11 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 5) (s := 12) M11L56G5H1J12 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 4) (s := 13) M11L56G5H1J13 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 3) (s := 14) M11L56G5H1J14 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 2) (s := 15) M11L56G5H1J15 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 1) (s := 16) M11L56G5H1J16 (rangeStep (f := (check10ForLg1g9g2 11 56 5 1)) (n := 0) (s := 17) M11L56G5H1J17 (rangeEnd (check10ForLg1g9g2 11 56 5 1) 18)))))))))))))))))
private theorem M11L56G5H2J1 : (check10ForLg1g9g2 11 56 5 2) 1 = true := by decide +kernel
private theorem M11L56G5H2J2 : (check10ForLg1g9g2 11 56 5 2) 2 = true := by decide +kernel
private theorem M11L56G5H2J3 : (check10ForLg1g9g2 11 56 5 2) 3 = true := by decide +kernel
private theorem M11L56G5H2J4 : (check10ForLg1g9g2 11 56 5 2) 4 = true := by decide +kernel
private theorem M11L56G5H2J5 : (check10ForLg1g9g2 11 56 5 2) 5 = true := by decide +kernel
private theorem M11L56G5H2J6 : (check10ForLg1g9g2 11 56 5 2) 6 = true := by decide +kernel
private theorem M11L56G5H2J7 : (check10ForLg1g9g2 11 56 5 2) 7 = true := by decide +kernel
private theorem M11L56G5H2J8 : (check10ForLg1g9g2 11 56 5 2) 8 = true := by decide +kernel
private theorem M11L56G5H2J9 : (check10ForLg1g9g2 11 56 5 2) 9 = true := by decide +kernel
private theorem M11L56G5H2J10 : (check10ForLg1g9g2 11 56 5 2) 10 = true := by decide +kernel
private theorem M11L56G5H2J11 : (check10ForLg1g9g2 11 56 5 2) 11 = true := by decide +kernel
private theorem M11L56G5H2J12 : (check10ForLg1g9g2 11 56 5 2) 12 = true := by decide +kernel
private theorem M11L56G5H2J13 : (check10ForLg1g9g2 11 56 5 2) 13 = true := by decide +kernel
private theorem M11L56G5H2J14 : (check10ForLg1g9g2 11 56 5 2) 14 = true := by decide +kernel
theorem M11L56G5H2 : check10ForLg1g9 11 56 5 2 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 56 5 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 13) (s := 1) M11L56G5H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 12) (s := 2) M11L56G5H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 11) (s := 3) M11L56G5H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 10) (s := 4) M11L56G5H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 9) (s := 5) M11L56G5H2J5 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 8) (s := 6) M11L56G5H2J6 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 7) (s := 7) M11L56G5H2J7 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 6) (s := 8) M11L56G5H2J8 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 5) (s := 9) M11L56G5H2J9 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 4) (s := 10) M11L56G5H2J10 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 3) (s := 11) M11L56G5H2J11 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 2) (s := 12) M11L56G5H2J12 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 1) (s := 13) M11L56G5H2J13 (rangeStep (f := (check10ForLg1g9g2 11 56 5 2)) (n := 0) (s := 14) M11L56G5H2J14 (rangeEnd (check10ForLg1g9g2 11 56 5 2) 15))))))))))))))
private theorem M11L56G5H3J1 : (check10ForLg1g9g2 11 56 5 3) 1 = true := by decide +kernel
private theorem M11L56G5H3J2 : (check10ForLg1g9g2 11 56 5 3) 2 = true := by decide +kernel
private theorem M11L56G5H3J3 : (check10ForLg1g9g2 11 56 5 3) 3 = true := by decide +kernel
private theorem M11L56G5H3J4 : (check10ForLg1g9g2 11 56 5 3) 4 = true := by decide +kernel
private theorem M11L56G5H3J5 : (check10ForLg1g9g2 11 56 5 3) 5 = true := by decide +kernel
private theorem M11L56G5H3J6 : (check10ForLg1g9g2 11 56 5 3) 6 = true := by decide +kernel
private theorem M11L56G5H3J7 : (check10ForLg1g9g2 11 56 5 3) 7 = true := by decide +kernel
private theorem M11L56G5H3J8 : (check10ForLg1g9g2 11 56 5 3) 8 = true := by decide +kernel
private theorem M11L56G5H3J9 : (check10ForLg1g9g2 11 56 5 3) 9 = true := by decide +kernel
private theorem M11L56G5H3J10 : (check10ForLg1g9g2 11 56 5 3) 10 = true := by decide +kernel
private theorem M11L56G5H3J11 : (check10ForLg1g9g2 11 56 5 3) 11 = true := by decide +kernel
theorem M11L56G5H3 : check10ForLg1g9 11 56 5 3 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 56 5 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 10) (s := 1) M11L56G5H3J1 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 9) (s := 2) M11L56G5H3J2 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 8) (s := 3) M11L56G5H3J3 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 7) (s := 4) M11L56G5H3J4 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 6) (s := 5) M11L56G5H3J5 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 5) (s := 6) M11L56G5H3J6 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 4) (s := 7) M11L56G5H3J7 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 3) (s := 8) M11L56G5H3J8 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 2) (s := 9) M11L56G5H3J9 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 1) (s := 10) M11L56G5H3J10 (rangeStep (f := (check10ForLg1g9g2 11 56 5 3)) (n := 0) (s := 11) M11L56G5H3J11 (rangeEnd (check10ForLg1g9g2 11 56 5 3) 12)))))))))))
private theorem M11L56G5H4J1 : (check10ForLg1g9g2 11 56 5 4) 1 = true := by decide +kernel
private theorem M11L56G5H4J2 : (check10ForLg1g9g2 11 56 5 4) 2 = true := by decide +kernel
private theorem M11L56G5H4J3 : (check10ForLg1g9g2 11 56 5 4) 3 = true := by decide +kernel
private theorem M11L56G5H4J4 : (check10ForLg1g9g2 11 56 5 4) 4 = true := by decide +kernel
private theorem M11L56G5H4J5 : (check10ForLg1g9g2 11 56 5 4) 5 = true := by decide +kernel
private theorem M11L56G5H4J6 : (check10ForLg1g9g2 11 56 5 4) 6 = true := by decide +kernel
private theorem M11L56G5H4J7 : (check10ForLg1g9g2 11 56 5 4) 7 = true := by decide +kernel
private theorem M11L56G5H4J8 : (check10ForLg1g9g2 11 56 5 4) 8 = true := by decide +kernel
theorem M11L56G5H4 : check10ForLg1g9 11 56 5 4 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 5 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 7) (s := 1) M11L56G5H4J1 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 6) (s := 2) M11L56G5H4J2 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 5) (s := 3) M11L56G5H4J3 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 4) (s := 4) M11L56G5H4J4 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 3) (s := 5) M11L56G5H4J5 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 2) (s := 6) M11L56G5H4J6 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 1) (s := 7) M11L56G5H4J7 (rangeStep (f := (check10ForLg1g9g2 11 56 5 4)) (n := 0) (s := 8) M11L56G5H4J8 (rangeEnd (check10ForLg1g9g2 11 56 5 4) 9))))))))
theorem M11L56G5H5 : check10ForLg1g9 11 56 5 5 = true := by decide +kernel
private theorem M11L56G5H6J1 : (check10ForLg1g9g2 11 56 5 6) 1 = true := by decide +kernel
private theorem M11L56G5H6J2 : (check10ForLg1g9g2 11 56 5 6) 2 = true := by decide +kernel
theorem M11L56G5H6 : check10ForLg1g9 11 56 5 6 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 5 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 5 6)) (n := 1) (s := 1) M11L56G5H6J1 (rangeStep (f := (check10ForLg1g9g2 11 56 5 6)) (n := 0) (s := 2) M11L56G5H6J2 (rangeEnd (check10ForLg1g9g2 11 56 5 6) 3))
theorem M11L56G5_ok : allRange 1 6 (check10ForLg1g9 11 56 5) = true := by
  change allRangeGo 6 1 (check10ForLg1g9 11 56 5) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 5) (s := 1) M11L56G5H1 (rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 4) (s := 2) M11L56G5H2 (rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 3) (s := 3) M11L56G5H3 (rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 2) (s := 4) M11L56G5H4 (rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 1) (s := 5) M11L56G5H5 (rangeStep (f := (check10ForLg1g9 11 56 5)) (n := 0) (s := 6) M11L56G5H6 (rangeEnd (check10ForLg1g9 11 56 5) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G6H1J1 : (check10ForLg1g9g2 11 56 6 1) 1 = true := by decide +kernel
private theorem M11L56G6H1J2 : (check10ForLg1g9g2 11 56 6 1) 2 = true := by decide +kernel
private theorem M11L56G6H1J3 : (check10ForLg1g9g2 11 56 6 1) 3 = true := by decide +kernel
private theorem M11L56G6H1J4 : (check10ForLg1g9g2 11 56 6 1) 4 = true := by decide +kernel
private theorem M11L56G6H1J5 : (check10ForLg1g9g2 11 56 6 1) 5 = true := by decide +kernel
private theorem M11L56G6H1J6 : (check10ForLg1g9g2 11 56 6 1) 6 = true := by decide +kernel
private theorem M11L56G6H1J7 : (check10ForLg1g9g2 11 56 6 1) 7 = true := by decide +kernel
private theorem M11L56G6H1J8 : (check10ForLg1g9g2 11 56 6 1) 8 = true := by decide +kernel
private theorem M11L56G6H1J9 : (check10ForLg1g9g2 11 56 6 1) 9 = true := by decide +kernel
private theorem M11L56G6H1J10 : (check10ForLg1g9g2 11 56 6 1) 10 = true := by decide +kernel
private theorem M11L56G6H1J11 : (check10ForLg1g9g2 11 56 6 1) 11 = true := by decide +kernel
private theorem M11L56G6H1J12 : (check10ForLg1g9g2 11 56 6 1) 12 = true := by decide +kernel
private theorem M11L56G6H1J13 : (check10ForLg1g9g2 11 56 6 1) 13 = true := by decide +kernel
private theorem M11L56G6H1J14 : (check10ForLg1g9g2 11 56 6 1) 14 = true := by decide +kernel
theorem M11L56G6H1 : check10ForLg1g9 11 56 6 1 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 56 6 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 13) (s := 1) M11L56G6H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 12) (s := 2) M11L56G6H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 11) (s := 3) M11L56G6H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 10) (s := 4) M11L56G6H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 9) (s := 5) M11L56G6H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 8) (s := 6) M11L56G6H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 7) (s := 7) M11L56G6H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 6) (s := 8) M11L56G6H1J8 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 5) (s := 9) M11L56G6H1J9 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 4) (s := 10) M11L56G6H1J10 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 3) (s := 11) M11L56G6H1J11 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 2) (s := 12) M11L56G6H1J12 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 1) (s := 13) M11L56G6H1J13 (rangeStep (f := (check10ForLg1g9g2 11 56 6 1)) (n := 0) (s := 14) M11L56G6H1J14 (rangeEnd (check10ForLg1g9g2 11 56 6 1) 15))))))))))))))
private theorem M11L56G6H2J1 : (check10ForLg1g9g2 11 56 6 2) 1 = true := by decide +kernel
private theorem M11L56G6H2J2 : (check10ForLg1g9g2 11 56 6 2) 2 = true := by decide +kernel
private theorem M11L56G6H2J3 : (check10ForLg1g9g2 11 56 6 2) 3 = true := by decide +kernel
private theorem M11L56G6H2J4 : (check10ForLg1g9g2 11 56 6 2) 4 = true := by decide +kernel
private theorem M11L56G6H2J5 : (check10ForLg1g9g2 11 56 6 2) 5 = true := by decide +kernel
private theorem M11L56G6H2J6 : (check10ForLg1g9g2 11 56 6 2) 6 = true := by decide +kernel
private theorem M11L56G6H2J7 : (check10ForLg1g9g2 11 56 6 2) 7 = true := by decide +kernel
private theorem M11L56G6H2J8 : (check10ForLg1g9g2 11 56 6 2) 8 = true := by decide +kernel
private theorem M11L56G6H2J9 : (check10ForLg1g9g2 11 56 6 2) 9 = true := by decide +kernel
private theorem M11L56G6H2J10 : (check10ForLg1g9g2 11 56 6 2) 10 = true := by decide +kernel
private theorem M11L56G6H2J11 : (check10ForLg1g9g2 11 56 6 2) 11 = true := by decide +kernel
theorem M11L56G6H2 : check10ForLg1g9 11 56 6 2 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 56 6 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 10) (s := 1) M11L56G6H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 9) (s := 2) M11L56G6H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 8) (s := 3) M11L56G6H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 7) (s := 4) M11L56G6H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 6) (s := 5) M11L56G6H2J5 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 5) (s := 6) M11L56G6H2J6 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 4) (s := 7) M11L56G6H2J7 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 3) (s := 8) M11L56G6H2J8 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 2) (s := 9) M11L56G6H2J9 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 1) (s := 10) M11L56G6H2J10 (rangeStep (f := (check10ForLg1g9g2 11 56 6 2)) (n := 0) (s := 11) M11L56G6H2J11 (rangeEnd (check10ForLg1g9g2 11 56 6 2) 12)))))))))))
private theorem M11L56G6H3J1 : (check10ForLg1g9g2 11 56 6 3) 1 = true := by decide +kernel
private theorem M11L56G6H3J2 : (check10ForLg1g9g2 11 56 6 3) 2 = true := by decide +kernel
private theorem M11L56G6H3J3 : (check10ForLg1g9g2 11 56 6 3) 3 = true := by decide +kernel
private theorem M11L56G6H3J4 : (check10ForLg1g9g2 11 56 6 3) 4 = true := by decide +kernel
private theorem M11L56G6H3J5 : (check10ForLg1g9g2 11 56 6 3) 5 = true := by decide +kernel
private theorem M11L56G6H3J6 : (check10ForLg1g9g2 11 56 6 3) 6 = true := by decide +kernel
private theorem M11L56G6H3J7 : (check10ForLg1g9g2 11 56 6 3) 7 = true := by decide +kernel
private theorem M11L56G6H3J8 : (check10ForLg1g9g2 11 56 6 3) 8 = true := by decide +kernel
theorem M11L56G6H3 : check10ForLg1g9 11 56 6 3 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 6 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 7) (s := 1) M11L56G6H3J1 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 6) (s := 2) M11L56G6H3J2 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 5) (s := 3) M11L56G6H3J3 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 4) (s := 4) M11L56G6H3J4 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 3) (s := 5) M11L56G6H3J5 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 2) (s := 6) M11L56G6H3J6 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 1) (s := 7) M11L56G6H3J7 (rangeStep (f := (check10ForLg1g9g2 11 56 6 3)) (n := 0) (s := 8) M11L56G6H3J8 (rangeEnd (check10ForLg1g9g2 11 56 6 3) 9))))))))
private theorem M11L56G6H4J1 : (check10ForLg1g9g2 11 56 6 4) 1 = true := by decide +kernel
private theorem M11L56G6H4J2 : (check10ForLg1g9g2 11 56 6 4) 2 = true := by decide +kernel
private theorem M11L56G6H4J3 : (check10ForLg1g9g2 11 56 6 4) 3 = true := by decide +kernel
private theorem M11L56G6H4J4 : (check10ForLg1g9g2 11 56 6 4) 4 = true := by decide +kernel
private theorem M11L56G6H4J5 : (check10ForLg1g9g2 11 56 6 4) 5 = true := by decide +kernel
theorem M11L56G6H4 : check10ForLg1g9 11 56 6 4 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 6 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 6 4)) (n := 4) (s := 1) M11L56G6H4J1 (rangeStep (f := (check10ForLg1g9g2 11 56 6 4)) (n := 3) (s := 2) M11L56G6H4J2 (rangeStep (f := (check10ForLg1g9g2 11 56 6 4)) (n := 2) (s := 3) M11L56G6H4J3 (rangeStep (f := (check10ForLg1g9g2 11 56 6 4)) (n := 1) (s := 4) M11L56G6H4J4 (rangeStep (f := (check10ForLg1g9g2 11 56 6 4)) (n := 0) (s := 5) M11L56G6H4J5 (rangeEnd (check10ForLg1g9g2 11 56 6 4) 6)))))
private theorem M11L56G6H5J1 : (check10ForLg1g9g2 11 56 6 5) 1 = true := by decide +kernel
private theorem M11L56G6H5J2 : (check10ForLg1g9g2 11 56 6 5) 2 = true := by decide +kernel
theorem M11L56G6H5 : check10ForLg1g9 11 56 6 5 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 6 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 6 5)) (n := 1) (s := 1) M11L56G6H5J1 (rangeStep (f := (check10ForLg1g9g2 11 56 6 5)) (n := 0) (s := 2) M11L56G6H5J2 (rangeEnd (check10ForLg1g9g2 11 56 6 5) 3))
theorem M11L56G6_ok : allRange 1 5 (check10ForLg1g9 11 56 6) = true := by
  change allRangeGo 5 1 (check10ForLg1g9 11 56 6) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 6)) (n := 4) (s := 1) M11L56G6H1 (rangeStep (f := (check10ForLg1g9 11 56 6)) (n := 3) (s := 2) M11L56G6H2 (rangeStep (f := (check10ForLg1g9 11 56 6)) (n := 2) (s := 3) M11L56G6H3 (rangeStep (f := (check10ForLg1g9 11 56 6)) (n := 1) (s := 4) M11L56G6H4 (rangeStep (f := (check10ForLg1g9 11 56 6)) (n := 0) (s := 5) M11L56G6H5 (rangeEnd (check10ForLg1g9 11 56 6) 6)))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G7H1J1 : (check10ForLg1g9g2 11 56 7 1) 1 = true := by decide +kernel
private theorem M11L56G7H1J2 : (check10ForLg1g9g2 11 56 7 1) 2 = true := by decide +kernel
private theorem M11L56G7H1J3 : (check10ForLg1g9g2 11 56 7 1) 3 = true := by decide +kernel
private theorem M11L56G7H1J4 : (check10ForLg1g9g2 11 56 7 1) 4 = true := by decide +kernel
private theorem M11L56G7H1J5 : (check10ForLg1g9g2 11 56 7 1) 5 = true := by decide +kernel
private theorem M11L56G7H1J6 : (check10ForLg1g9g2 11 56 7 1) 6 = true := by decide +kernel
private theorem M11L56G7H1J7 : (check10ForLg1g9g2 11 56 7 1) 7 = true := by decide +kernel
private theorem M11L56G7H1J8 : (check10ForLg1g9g2 11 56 7 1) 8 = true := by decide +kernel
private theorem M11L56G7H1J9 : (check10ForLg1g9g2 11 56 7 1) 9 = true := by decide +kernel
private theorem M11L56G7H1J10 : (check10ForLg1g9g2 11 56 7 1) 10 = true := by decide +kernel
private theorem M11L56G7H1J11 : (check10ForLg1g9g2 11 56 7 1) 11 = true := by decide +kernel
theorem M11L56G7H1 : check10ForLg1g9 11 56 7 1 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 56 7 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 10) (s := 1) M11L56G7H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 9) (s := 2) M11L56G7H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 8) (s := 3) M11L56G7H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 7) (s := 4) M11L56G7H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 6) (s := 5) M11L56G7H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 5) (s := 6) M11L56G7H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 4) (s := 7) M11L56G7H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 3) (s := 8) M11L56G7H1J8 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 2) (s := 9) M11L56G7H1J9 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 1) (s := 10) M11L56G7H1J10 (rangeStep (f := (check10ForLg1g9g2 11 56 7 1)) (n := 0) (s := 11) M11L56G7H1J11 (rangeEnd (check10ForLg1g9g2 11 56 7 1) 12)))))))))))
private theorem M11L56G7H2J1 : (check10ForLg1g9g2 11 56 7 2) 1 = true := by decide +kernel
private theorem M11L56G7H2J2 : (check10ForLg1g9g2 11 56 7 2) 2 = true := by decide +kernel
private theorem M11L56G7H2J3 : (check10ForLg1g9g2 11 56 7 2) 3 = true := by decide +kernel
private theorem M11L56G7H2J4 : (check10ForLg1g9g2 11 56 7 2) 4 = true := by decide +kernel
private theorem M11L56G7H2J5 : (check10ForLg1g9g2 11 56 7 2) 5 = true := by decide +kernel
private theorem M11L56G7H2J6 : (check10ForLg1g9g2 11 56 7 2) 6 = true := by decide +kernel
private theorem M11L56G7H2J7 : (check10ForLg1g9g2 11 56 7 2) 7 = true := by decide +kernel
private theorem M11L56G7H2J8 : (check10ForLg1g9g2 11 56 7 2) 8 = true := by decide +kernel
theorem M11L56G7H2 : check10ForLg1g9 11 56 7 2 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 7 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 7) (s := 1) M11L56G7H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 6) (s := 2) M11L56G7H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 5) (s := 3) M11L56G7H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 4) (s := 4) M11L56G7H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 3) (s := 5) M11L56G7H2J5 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 2) (s := 6) M11L56G7H2J6 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 1) (s := 7) M11L56G7H2J7 (rangeStep (f := (check10ForLg1g9g2 11 56 7 2)) (n := 0) (s := 8) M11L56G7H2J8 (rangeEnd (check10ForLg1g9g2 11 56 7 2) 9))))))))
private theorem M11L56G7H3J1 : (check10ForLg1g9g2 11 56 7 3) 1 = true := by decide +kernel
private theorem M11L56G7H3J2 : (check10ForLg1g9g2 11 56 7 3) 2 = true := by decide +kernel
private theorem M11L56G7H3J3 : (check10ForLg1g9g2 11 56 7 3) 3 = true := by decide +kernel
private theorem M11L56G7H3J4 : (check10ForLg1g9g2 11 56 7 3) 4 = true := by decide +kernel
private theorem M11L56G7H3J5 : (check10ForLg1g9g2 11 56 7 3) 5 = true := by decide +kernel
theorem M11L56G7H3 : check10ForLg1g9 11 56 7 3 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 7 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 7 3)) (n := 4) (s := 1) M11L56G7H3J1 (rangeStep (f := (check10ForLg1g9g2 11 56 7 3)) (n := 3) (s := 2) M11L56G7H3J2 (rangeStep (f := (check10ForLg1g9g2 11 56 7 3)) (n := 2) (s := 3) M11L56G7H3J3 (rangeStep (f := (check10ForLg1g9g2 11 56 7 3)) (n := 1) (s := 4) M11L56G7H3J4 (rangeStep (f := (check10ForLg1g9g2 11 56 7 3)) (n := 0) (s := 5) M11L56G7H3J5 (rangeEnd (check10ForLg1g9g2 11 56 7 3) 6)))))
private theorem M11L56G7H4J1 : (check10ForLg1g9g2 11 56 7 4) 1 = true := by decide +kernel
private theorem M11L56G7H4J2 : (check10ForLg1g9g2 11 56 7 4) 2 = true := by decide +kernel
theorem M11L56G7H4 : check10ForLg1g9 11 56 7 4 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 7 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 7 4)) (n := 1) (s := 1) M11L56G7H4J1 (rangeStep (f := (check10ForLg1g9g2 11 56 7 4)) (n := 0) (s := 2) M11L56G7H4J2 (rangeEnd (check10ForLg1g9g2 11 56 7 4) 3))
theorem M11L56G7_ok : allRange 1 4 (check10ForLg1g9 11 56 7) = true := by
  change allRangeGo 4 1 (check10ForLg1g9 11 56 7) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 7)) (n := 3) (s := 1) M11L56G7H1 (rangeStep (f := (check10ForLg1g9 11 56 7)) (n := 2) (s := 2) M11L56G7H2 (rangeStep (f := (check10ForLg1g9 11 56 7)) (n := 1) (s := 3) M11L56G7H3 (rangeStep (f := (check10ForLg1g9 11 56 7)) (n := 0) (s := 4) M11L56G7H4 (rangeEnd (check10ForLg1g9 11 56 7) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G8H1J1 : (check10ForLg1g9g2 11 56 8 1) 1 = true := by decide +kernel
private theorem M11L56G8H1J2 : (check10ForLg1g9g2 11 56 8 1) 2 = true := by decide +kernel
private theorem M11L56G8H1J3 : (check10ForLg1g9g2 11 56 8 1) 3 = true := by decide +kernel
private theorem M11L56G8H1J4 : (check10ForLg1g9g2 11 56 8 1) 4 = true := by decide +kernel
private theorem M11L56G8H1J5 : (check10ForLg1g9g2 11 56 8 1) 5 = true := by decide +kernel
private theorem M11L56G8H1J6 : (check10ForLg1g9g2 11 56 8 1) 6 = true := by decide +kernel
private theorem M11L56G8H1J7 : (check10ForLg1g9g2 11 56 8 1) 7 = true := by decide +kernel
private theorem M11L56G8H1J8 : (check10ForLg1g9g2 11 56 8 1) 8 = true := by decide +kernel
theorem M11L56G8H1 : check10ForLg1g9 11 56 8 1 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 56 8 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 7) (s := 1) M11L56G8H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 6) (s := 2) M11L56G8H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 5) (s := 3) M11L56G8H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 4) (s := 4) M11L56G8H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 3) (s := 5) M11L56G8H1J5 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 2) (s := 6) M11L56G8H1J6 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 1) (s := 7) M11L56G8H1J7 (rangeStep (f := (check10ForLg1g9g2 11 56 8 1)) (n := 0) (s := 8) M11L56G8H1J8 (rangeEnd (check10ForLg1g9g2 11 56 8 1) 9))))))))
private theorem M11L56G8H2J1 : (check10ForLg1g9g2 11 56 8 2) 1 = true := by decide +kernel
private theorem M11L56G8H2J2 : (check10ForLg1g9g2 11 56 8 2) 2 = true := by decide +kernel
private theorem M11L56G8H2J3 : (check10ForLg1g9g2 11 56 8 2) 3 = true := by decide +kernel
private theorem M11L56G8H2J4 : (check10ForLg1g9g2 11 56 8 2) 4 = true := by decide +kernel
private theorem M11L56G8H2J5 : (check10ForLg1g9g2 11 56 8 2) 5 = true := by decide +kernel
theorem M11L56G8H2 : check10ForLg1g9 11 56 8 2 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 8 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 8 2)) (n := 4) (s := 1) M11L56G8H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 8 2)) (n := 3) (s := 2) M11L56G8H2J2 (rangeStep (f := (check10ForLg1g9g2 11 56 8 2)) (n := 2) (s := 3) M11L56G8H2J3 (rangeStep (f := (check10ForLg1g9g2 11 56 8 2)) (n := 1) (s := 4) M11L56G8H2J4 (rangeStep (f := (check10ForLg1g9g2 11 56 8 2)) (n := 0) (s := 5) M11L56G8H2J5 (rangeEnd (check10ForLg1g9g2 11 56 8 2) 6)))))
private theorem M11L56G8H3J1 : (check10ForLg1g9g2 11 56 8 3) 1 = true := by decide +kernel
private theorem M11L56G8H3J2 : (check10ForLg1g9g2 11 56 8 3) 2 = true := by decide +kernel
theorem M11L56G8H3 : check10ForLg1g9 11 56 8 3 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 8 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 8 3)) (n := 1) (s := 1) M11L56G8H3J1 (rangeStep (f := (check10ForLg1g9g2 11 56 8 3)) (n := 0) (s := 2) M11L56G8H3J2 (rangeEnd (check10ForLg1g9g2 11 56 8 3) 3))
theorem M11L56G8_ok : allRange 1 3 (check10ForLg1g9 11 56 8) = true := by
  change allRangeGo 3 1 (check10ForLg1g9 11 56 8) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 8)) (n := 2) (s := 1) M11L56G8H1 (rangeStep (f := (check10ForLg1g9 11 56 8)) (n := 1) (s := 2) M11L56G8H2 (rangeStep (f := (check10ForLg1g9 11 56 8)) (n := 0) (s := 3) M11L56G8H3 (rangeEnd (check10ForLg1g9 11 56 8) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L56G9H1J1 : (check10ForLg1g9g2 11 56 9 1) 1 = true := by decide +kernel
private theorem M11L56G9H1J2 : (check10ForLg1g9g2 11 56 9 1) 2 = true := by decide +kernel
private theorem M11L56G9H1J3 : (check10ForLg1g9g2 11 56 9 1) 3 = true := by decide +kernel
private theorem M11L56G9H1J4 : (check10ForLg1g9g2 11 56 9 1) 4 = true := by decide +kernel
private theorem M11L56G9H1J5 : (check10ForLg1g9g2 11 56 9 1) 5 = true := by decide +kernel
theorem M11L56G9H1 : check10ForLg1g9 11 56 9 1 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 56 9 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 9 1)) (n := 4) (s := 1) M11L56G9H1J1 (rangeStep (f := (check10ForLg1g9g2 11 56 9 1)) (n := 3) (s := 2) M11L56G9H1J2 (rangeStep (f := (check10ForLg1g9g2 11 56 9 1)) (n := 2) (s := 3) M11L56G9H1J3 (rangeStep (f := (check10ForLg1g9g2 11 56 9 1)) (n := 1) (s := 4) M11L56G9H1J4 (rangeStep (f := (check10ForLg1g9g2 11 56 9 1)) (n := 0) (s := 5) M11L56G9H1J5 (rangeEnd (check10ForLg1g9g2 11 56 9 1) 6)))))
private theorem M11L56G9H2J1 : (check10ForLg1g9g2 11 56 9 2) 1 = true := by decide +kernel
private theorem M11L56G9H2J2 : (check10ForLg1g9g2 11 56 9 2) 2 = true := by decide +kernel
theorem M11L56G9H2 : check10ForLg1g9 11 56 9 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 56 9 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 56 9 2)) (n := 1) (s := 1) M11L56G9H2J1 (rangeStep (f := (check10ForLg1g9g2 11 56 9 2)) (n := 0) (s := 2) M11L56G9H2J2 (rangeEnd (check10ForLg1g9g2 11 56 9 2) 3))
theorem M11L56G9_ok : allRange 1 2 (check10ForLg1g9 11 56 9) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 11 56 9) = true
  exact rangeStep (f := (check10ForLg1g9 11 56 9)) (n := 1) (s := 1) M11L56G9H1 (rangeStep (f := (check10ForLg1g9 11 56 9)) (n := 0) (s := 2) M11L56G9H2 (rangeEnd (check10ForLg1g9 11 56 9) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L57G1H1 : check10ForLg1g9 11 57 1 1 = true := by decide +kernel
theorem M11L57G1H2 : check10ForLg1g9 11 57 1 2 = true := by decide +kernel
theorem M11L57G1H3 : check10ForLg1g9 11 57 1 3 = true := by decide +kernel
theorem M11L57G1H4 : check10ForLg1g9 11 57 1 4 = true := by decide +kernel
theorem M11L57G1H5 : check10ForLg1g9 11 57 1 5 = true := by decide +kernel
theorem M11L57G1H6 : check10ForLg1g9 11 57 1 6 = true := by decide +kernel
theorem M11L57G1H7 : check10ForLg1g9 11 57 1 7 = true := by decide +kernel
theorem M11L57G1H8 : check10ForLg1g9 11 57 1 8 = true := by decide +kernel
theorem M11L57G1H9 : check10ForLg1g9 11 57 1 9 = true := by decide +kernel
theorem M11L57G1H10 : check10ForLg1g9 11 57 1 10 = true := by decide +kernel
theorem M11L57G1H11 : check10ForLg1g9 11 57 1 11 = true := by decide +kernel
theorem M11L57G1H12 : check10ForLg1g9 11 57 1 12 = true := by decide +kernel
theorem M11L57G1_ok : allRange 1 12 (check10ForLg1g9 11 57 1) = true := by
  change allRangeGo 12 1 (check10ForLg1g9 11 57 1) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 11) (s := 1) M11L57G1H1 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 10) (s := 2) M11L57G1H2 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 9) (s := 3) M11L57G1H3 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 8) (s := 4) M11L57G1H4 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 7) (s := 5) M11L57G1H5 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 6) (s := 6) M11L57G1H6 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 5) (s := 7) M11L57G1H7 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 4) (s := 8) M11L57G1H8 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 3) (s := 9) M11L57G1H9 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 2) (s := 10) M11L57G1H10 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 1) (s := 11) M11L57G1H11 (rangeStep (f := (check10ForLg1g9 11 57 1)) (n := 0) (s := 12) M11L57G1H12 (rangeEnd (check10ForLg1g9 11 57 1) 13))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G10H1J1 : (check10ForLg1g9g2 11 57 10 1) 1 = true := by decide +kernel
private theorem M11L57G10H1J2 : (check10ForLg1g9g2 11 57 10 1) 2 = true := by decide +kernel
private theorem M11L57G10H1J3 : (check10ForLg1g9g2 11 57 10 1) 3 = true := by decide +kernel
private theorem M11L57G10H1J4 : (check10ForLg1g9g2 11 57 10 1) 4 = true := by decide +kernel
private theorem M11L57G10H1J5 : (check10ForLg1g9g2 11 57 10 1) 5 = true := by decide +kernel
private theorem M11L57G10H1J6 : (check10ForLg1g9g2 11 57 10 1) 6 = true := by decide +kernel
private theorem M11L57G10H1J7 : (check10ForLg1g9g2 11 57 10 1) 7 = true := by decide +kernel
private theorem M11L57G10H1J8 : (check10ForLg1g9g2 11 57 10 1) 8 = true := by decide +kernel
theorem M11L57G10H1 : check10ForLg1g9 11 57 10 1 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 10 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 7) (s := 1) M11L57G10H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 6) (s := 2) M11L57G10H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 5) (s := 3) M11L57G10H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 4) (s := 4) M11L57G10H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 3) (s := 5) M11L57G10H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 2) (s := 6) M11L57G10H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 1) (s := 7) M11L57G10H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 10 1)) (n := 0) (s := 8) M11L57G10H1J8 (rangeEnd (check10ForLg1g9g2 11 57 10 1) 9))))))))
private theorem M11L57G10H2J1 : (check10ForLg1g9g2 11 57 10 2) 1 = true := by decide +kernel
private theorem M11L57G10H2J2 : (check10ForLg1g9g2 11 57 10 2) 2 = true := by decide +kernel
private theorem M11L57G10H2J3 : (check10ForLg1g9g2 11 57 10 2) 3 = true := by decide +kernel
private theorem M11L57G10H2J4 : (check10ForLg1g9g2 11 57 10 2) 4 = true := by decide +kernel
private theorem M11L57G10H2J5 : (check10ForLg1g9g2 11 57 10 2) 5 = true := by decide +kernel
theorem M11L57G10H2 : check10ForLg1g9 11 57 10 2 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 10 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 10 2)) (n := 4) (s := 1) M11L57G10H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 10 2)) (n := 3) (s := 2) M11L57G10H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 10 2)) (n := 2) (s := 3) M11L57G10H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 10 2)) (n := 1) (s := 4) M11L57G10H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 10 2)) (n := 0) (s := 5) M11L57G10H2J5 (rangeEnd (check10ForLg1g9g2 11 57 10 2) 6)))))
private theorem M11L57G10H3J1 : (check10ForLg1g9g2 11 57 10 3) 1 = true := by decide +kernel
private theorem M11L57G10H3J2 : (check10ForLg1g9g2 11 57 10 3) 2 = true := by decide +kernel
theorem M11L57G10H3 : check10ForLg1g9 11 57 10 3 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 10 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 10 3)) (n := 1) (s := 1) M11L57G10H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 10 3)) (n := 0) (s := 2) M11L57G10H3J2 (rangeEnd (check10ForLg1g9g2 11 57 10 3) 3))
theorem M11L57G10_ok : allRange 1 3 (check10ForLg1g9 11 57 10) = true := by
  change allRangeGo 3 1 (check10ForLg1g9 11 57 10) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 10)) (n := 2) (s := 1) M11L57G10H1 (rangeStep (f := (check10ForLg1g9 11 57 10)) (n := 1) (s := 2) M11L57G10H2 (rangeStep (f := (check10ForLg1g9 11 57 10)) (n := 0) (s := 3) M11L57G10H3 (rangeEnd (check10ForLg1g9 11 57 10) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G11H1J1 : (check10ForLg1g9g2 11 57 11 1) 1 = true := by decide +kernel
private theorem M11L57G11H1J2 : (check10ForLg1g9g2 11 57 11 1) 2 = true := by decide +kernel
private theorem M11L57G11H1J3 : (check10ForLg1g9g2 11 57 11 1) 3 = true := by decide +kernel
private theorem M11L57G11H1J4 : (check10ForLg1g9g2 11 57 11 1) 4 = true := by decide +kernel
private theorem M11L57G11H1J5 : (check10ForLg1g9g2 11 57 11 1) 5 = true := by decide +kernel
theorem M11L57G11H1 : check10ForLg1g9 11 57 11 1 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 11 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 11 1)) (n := 4) (s := 1) M11L57G11H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 11 1)) (n := 3) (s := 2) M11L57G11H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 11 1)) (n := 2) (s := 3) M11L57G11H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 11 1)) (n := 1) (s := 4) M11L57G11H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 11 1)) (n := 0) (s := 5) M11L57G11H1J5 (rangeEnd (check10ForLg1g9g2 11 57 11 1) 6)))))
private theorem M11L57G11H2J1 : (check10ForLg1g9g2 11 57 11 2) 1 = true := by decide +kernel
private theorem M11L57G11H2J2 : (check10ForLg1g9g2 11 57 11 2) 2 = true := by decide +kernel
theorem M11L57G11H2 : check10ForLg1g9 11 57 11 2 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 11 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 11 2)) (n := 1) (s := 1) M11L57G11H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 11 2)) (n := 0) (s := 2) M11L57G11H2J2 (rangeEnd (check10ForLg1g9g2 11 57 11 2) 3))
theorem M11L57G11_ok : allRange 1 2 (check10ForLg1g9 11 57 11) = true := by
  change allRangeGo 2 1 (check10ForLg1g9 11 57 11) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 11)) (n := 1) (s := 1) M11L57G11H1 (rangeStep (f := (check10ForLg1g9 11 57 11)) (n := 0) (s := 2) M11L57G11H2 (rangeEnd (check10ForLg1g9 11 57 11) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G12H1J1 : (check10ForLg1g9g2 11 57 12 1) 1 = true := by decide +kernel
private theorem M11L57G12H1J2 : (check10ForLg1g9g2 11 57 12 1) 2 = true := by decide +kernel
theorem M11L57G12H1 : check10ForLg1g9 11 57 12 1 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 12 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 12 1)) (n := 1) (s := 1) M11L57G12H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 12 1)) (n := 0) (s := 2) M11L57G12H1J2 (rangeEnd (check10ForLg1g9g2 11 57 12 1) 3))
theorem M11L57G12_ok : allRange 1 1 (check10ForLg1g9 11 57 12) = true := by
  change allRangeGo 1 1 (check10ForLg1g9 11 57 12) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 12)) (n := 0) (s := 1) M11L57G12H1 (rangeEnd (check10ForLg1g9 11 57 12) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L57G2H1 : check10ForLg1g9 11 57 2 1 = true := by decide +kernel
theorem M11L57G2H2 : check10ForLg1g9 11 57 2 2 = true := by decide +kernel
theorem M11L57G2H3 : check10ForLg1g9 11 57 2 3 = true := by decide +kernel
theorem M11L57G2H4 : check10ForLg1g9 11 57 2 4 = true := by decide +kernel
theorem M11L57G2H5 : check10ForLg1g9 11 57 2 5 = true := by decide +kernel
theorem M11L57G2H6 : check10ForLg1g9 11 57 2 6 = true := by decide +kernel
theorem M11L57G2H7 : check10ForLg1g9 11 57 2 7 = true := by decide +kernel
theorem M11L57G2H8 : check10ForLg1g9 11 57 2 8 = true := by decide +kernel
theorem M11L57G2H9 : check10ForLg1g9 11 57 2 9 = true := by decide +kernel
theorem M11L57G2H10 : check10ForLg1g9 11 57 2 10 = true := by decide +kernel
theorem M11L57G2H11 : check10ForLg1g9 11 57 2 11 = true := by decide +kernel
theorem M11L57G2_ok : allRange 1 11 (check10ForLg1g9 11 57 2) = true := by
  change allRangeGo 11 1 (check10ForLg1g9 11 57 2) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 10) (s := 1) M11L57G2H1 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 9) (s := 2) M11L57G2H2 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 8) (s := 3) M11L57G2H3 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 7) (s := 4) M11L57G2H4 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 6) (s := 5) M11L57G2H5 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 5) (s := 6) M11L57G2H6 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 4) (s := 7) M11L57G2H7 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 3) (s := 8) M11L57G2H8 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 2) (s := 9) M11L57G2H9 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 1) (s := 10) M11L57G2H10 (rangeStep (f := (check10ForLg1g9 11 57 2)) (n := 0) (s := 11) M11L57G2H11 (rangeEnd (check10ForLg1g9 11 57 2) 12)))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G3H1J1 : (check10ForLg1g9g2 11 57 3 1) 1 = true := by decide +kernel
private theorem M11L57G3H1J2 : (check10ForLg1g9g2 11 57 3 1) 2 = true := by decide +kernel
private theorem M11L57G3H1J3 : (check10ForLg1g9g2 11 57 3 1) 3 = true := by decide +kernel
private theorem M11L57G3H1J4 : (check10ForLg1g9g2 11 57 3 1) 4 = true := by decide +kernel
private theorem M11L57G3H1J5 : (check10ForLg1g9g2 11 57 3 1) 5 = true := by decide +kernel
private theorem M11L57G3H1J6 : (check10ForLg1g9g2 11 57 3 1) 6 = true := by decide +kernel
private theorem M11L57G3H1J7 : (check10ForLg1g9g2 11 57 3 1) 7 = true := by decide +kernel
private theorem M11L57G3H1J8 : (check10ForLg1g9g2 11 57 3 1) 8 = true := by decide +kernel
private theorem M11L57G3H1J9 : (check10ForLg1g9g2 11 57 3 1) 9 = true := by decide +kernel
private theorem M11L57G3H1J10 : (check10ForLg1g9g2 11 57 3 1) 10 = true := by decide +kernel
private theorem M11L57G3H1J11 : (check10ForLg1g9g2 11 57 3 1) 11 = true := by decide +kernel
private theorem M11L57G3H1J12 : (check10ForLg1g9g2 11 57 3 1) 12 = true := by decide +kernel
private theorem M11L57G3H1J13 : (check10ForLg1g9g2 11 57 3 1) 13 = true := by decide +kernel
private theorem M11L57G3H1J14 : (check10ForLg1g9g2 11 57 3 1) 14 = true := by decide +kernel
private theorem M11L57G3H1J15 : (check10ForLg1g9g2 11 57 3 1) 15 = true := by decide +kernel
private theorem M11L57G3H1J16 : (check10ForLg1g9g2 11 57 3 1) 16 = true := by decide +kernel
private theorem M11L57G3H1J17 : (check10ForLg1g9g2 11 57 3 1) 17 = true := by decide +kernel
private theorem M11L57G3H1J18 : (check10ForLg1g9g2 11 57 3 1) 18 = true := by decide +kernel
private theorem M11L57G3H1J19 : (check10ForLg1g9g2 11 57 3 1) 19 = true := by decide +kernel
private theorem M11L57G3H1J20 : (check10ForLg1g9g2 11 57 3 1) 20 = true := by decide +kernel
private theorem M11L57G3H1J21 : (check10ForLg1g9g2 11 57 3 1) 21 = true := by decide +kernel
private theorem M11L57G3H1J22 : (check10ForLg1g9g2 11 57 3 1) 22 = true := by decide +kernel
private theorem M11L57G3H1J23 : (check10ForLg1g9g2 11 57 3 1) 23 = true := by decide +kernel
private theorem M11L57G3H1J24 : (check10ForLg1g9g2 11 57 3 1) 24 = true := by decide +kernel
private theorem M11L57G3H1J25 : (check10ForLg1g9g2 11 57 3 1) 25 = true := by decide +kernel
private theorem M11L57G3H1J26 : (check10ForLg1g9g2 11 57 3 1) 26 = true := by decide +kernel
private theorem M11L57G3H1J27 : (check10ForLg1g9g2 11 57 3 1) 27 = true := by decide +kernel
private theorem M11L57G3H1J28 : (check10ForLg1g9g2 11 57 3 1) 28 = true := by decide +kernel
private theorem M11L57G3H1J29 : (check10ForLg1g9g2 11 57 3 1) 29 = true := by decide +kernel
theorem M11L57G3H1 : check10ForLg1g9 11 57 3 1 = true := by
  change allRangeGo 29 1 (check10ForLg1g9g2 11 57 3 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 28) (s := 1) M11L57G3H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 27) (s := 2) M11L57G3H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 26) (s := 3) M11L57G3H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 25) (s := 4) M11L57G3H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 24) (s := 5) M11L57G3H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 23) (s := 6) M11L57G3H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 22) (s := 7) M11L57G3H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 21) (s := 8) M11L57G3H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 20) (s := 9) M11L57G3H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 19) (s := 10) M11L57G3H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 18) (s := 11) M11L57G3H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 17) (s := 12) M11L57G3H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 16) (s := 13) M11L57G3H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 15) (s := 14) M11L57G3H1J14 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 14) (s := 15) M11L57G3H1J15 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 13) (s := 16) M11L57G3H1J16 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 12) (s := 17) M11L57G3H1J17 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 11) (s := 18) M11L57G3H1J18 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 10) (s := 19) M11L57G3H1J19 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 9) (s := 20) M11L57G3H1J20 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 8) (s := 21) M11L57G3H1J21 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 7) (s := 22) M11L57G3H1J22 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 6) (s := 23) M11L57G3H1J23 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 5) (s := 24) M11L57G3H1J24 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 4) (s := 25) M11L57G3H1J25 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 3) (s := 26) M11L57G3H1J26 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 2) (s := 27) M11L57G3H1J27 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 1) (s := 28) M11L57G3H1J28 (rangeStep (f := (check10ForLg1g9g2 11 57 3 1)) (n := 0) (s := 29) M11L57G3H1J29 (rangeEnd (check10ForLg1g9g2 11 57 3 1) 30)))))))))))))))))))))))))))))
private theorem M11L57G3H2J1 : (check10ForLg1g9g2 11 57 3 2) 1 = true := by decide +kernel
private theorem M11L57G3H2J2 : (check10ForLg1g9g2 11 57 3 2) 2 = true := by decide +kernel
private theorem M11L57G3H2J3 : (check10ForLg1g9g2 11 57 3 2) 3 = true := by decide +kernel
private theorem M11L57G3H2J4 : (check10ForLg1g9g2 11 57 3 2) 4 = true := by decide +kernel
private theorem M11L57G3H2J5 : (check10ForLg1g9g2 11 57 3 2) 5 = true := by decide +kernel
private theorem M11L57G3H2J6 : (check10ForLg1g9g2 11 57 3 2) 6 = true := by decide +kernel
private theorem M11L57G3H2J7 : (check10ForLg1g9g2 11 57 3 2) 7 = true := by decide +kernel
private theorem M11L57G3H2J8 : (check10ForLg1g9g2 11 57 3 2) 8 = true := by decide +kernel
private theorem M11L57G3H2J9 : (check10ForLg1g9g2 11 57 3 2) 9 = true := by decide +kernel
private theorem M11L57G3H2J10 : (check10ForLg1g9g2 11 57 3 2) 10 = true := by decide +kernel
private theorem M11L57G3H2J11 : (check10ForLg1g9g2 11 57 3 2) 11 = true := by decide +kernel
private theorem M11L57G3H2J12 : (check10ForLg1g9g2 11 57 3 2) 12 = true := by decide +kernel
private theorem M11L57G3H2J13 : (check10ForLg1g9g2 11 57 3 2) 13 = true := by decide +kernel
private theorem M11L57G3H2J14 : (check10ForLg1g9g2 11 57 3 2) 14 = true := by decide +kernel
private theorem M11L57G3H2J15 : (check10ForLg1g9g2 11 57 3 2) 15 = true := by decide +kernel
private theorem M11L57G3H2J16 : (check10ForLg1g9g2 11 57 3 2) 16 = true := by decide +kernel
private theorem M11L57G3H2J17 : (check10ForLg1g9g2 11 57 3 2) 17 = true := by decide +kernel
private theorem M11L57G3H2J18 : (check10ForLg1g9g2 11 57 3 2) 18 = true := by decide +kernel
private theorem M11L57G3H2J19 : (check10ForLg1g9g2 11 57 3 2) 19 = true := by decide +kernel
private theorem M11L57G3H2J20 : (check10ForLg1g9g2 11 57 3 2) 20 = true := by decide +kernel
private theorem M11L57G3H2J21 : (check10ForLg1g9g2 11 57 3 2) 21 = true := by decide +kernel
private theorem M11L57G3H2J22 : (check10ForLg1g9g2 11 57 3 2) 22 = true := by decide +kernel
private theorem M11L57G3H2J23 : (check10ForLg1g9g2 11 57 3 2) 23 = true := by decide +kernel
private theorem M11L57G3H2J24 : (check10ForLg1g9g2 11 57 3 2) 24 = true := by decide +kernel
private theorem M11L57G3H2J25 : (check10ForLg1g9g2 11 57 3 2) 25 = true := by decide +kernel
private theorem M11L57G3H2J26 : (check10ForLg1g9g2 11 57 3 2) 26 = true := by decide +kernel
theorem M11L57G3H2 : check10ForLg1g9 11 57 3 2 = true := by
  change allRangeGo 26 1 (check10ForLg1g9g2 11 57 3 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 25) (s := 1) M11L57G3H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 24) (s := 2) M11L57G3H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 23) (s := 3) M11L57G3H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 22) (s := 4) M11L57G3H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 21) (s := 5) M11L57G3H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 20) (s := 6) M11L57G3H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 19) (s := 7) M11L57G3H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 18) (s := 8) M11L57G3H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 17) (s := 9) M11L57G3H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 16) (s := 10) M11L57G3H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 15) (s := 11) M11L57G3H2J11 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 14) (s := 12) M11L57G3H2J12 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 13) (s := 13) M11L57G3H2J13 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 12) (s := 14) M11L57G3H2J14 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 11) (s := 15) M11L57G3H2J15 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 10) (s := 16) M11L57G3H2J16 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 9) (s := 17) M11L57G3H2J17 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 8) (s := 18) M11L57G3H2J18 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 7) (s := 19) M11L57G3H2J19 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 6) (s := 20) M11L57G3H2J20 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 5) (s := 21) M11L57G3H2J21 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 4) (s := 22) M11L57G3H2J22 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 3) (s := 23) M11L57G3H2J23 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 2) (s := 24) M11L57G3H2J24 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 1) (s := 25) M11L57G3H2J25 (rangeStep (f := (check10ForLg1g9g2 11 57 3 2)) (n := 0) (s := 26) M11L57G3H2J26 (rangeEnd (check10ForLg1g9g2 11 57 3 2) 27))))))))))))))))))))))))))
theorem M11L57G3H3 : check10ForLg1g9 11 57 3 3 = true := by decide +kernel
private theorem M11L57G3H4J1 : (check10ForLg1g9g2 11 57 3 4) 1 = true := by decide +kernel
private theorem M11L57G3H4J2 : (check10ForLg1g9g2 11 57 3 4) 2 = true := by decide +kernel
private theorem M11L57G3H4J3 : (check10ForLg1g9g2 11 57 3 4) 3 = true := by decide +kernel
private theorem M11L57G3H4J4 : (check10ForLg1g9g2 11 57 3 4) 4 = true := by decide +kernel
private theorem M11L57G3H4J5 : (check10ForLg1g9g2 11 57 3 4) 5 = true := by decide +kernel
private theorem M11L57G3H4J6 : (check10ForLg1g9g2 11 57 3 4) 6 = true := by decide +kernel
private theorem M11L57G3H4J7 : (check10ForLg1g9g2 11 57 3 4) 7 = true := by decide +kernel
private theorem M11L57G3H4J8 : (check10ForLg1g9g2 11 57 3 4) 8 = true := by decide +kernel
private theorem M11L57G3H4J9 : (check10ForLg1g9g2 11 57 3 4) 9 = true := by decide +kernel
private theorem M11L57G3H4J10 : (check10ForLg1g9g2 11 57 3 4) 10 = true := by decide +kernel
private theorem M11L57G3H4J11 : (check10ForLg1g9g2 11 57 3 4) 11 = true := by decide +kernel
private theorem M11L57G3H4J12 : (check10ForLg1g9g2 11 57 3 4) 12 = true := by decide +kernel
private theorem M11L57G3H4J13 : (check10ForLg1g9g2 11 57 3 4) 13 = true := by decide +kernel
private theorem M11L57G3H4J14 : (check10ForLg1g9g2 11 57 3 4) 14 = true := by decide +kernel
private theorem M11L57G3H4J15 : (check10ForLg1g9g2 11 57 3 4) 15 = true := by decide +kernel
private theorem M11L57G3H4J16 : (check10ForLg1g9g2 11 57 3 4) 16 = true := by decide +kernel
private theorem M11L57G3H4J17 : (check10ForLg1g9g2 11 57 3 4) 17 = true := by decide +kernel
private theorem M11L57G3H4J18 : (check10ForLg1g9g2 11 57 3 4) 18 = true := by decide +kernel
private theorem M11L57G3H4J19 : (check10ForLg1g9g2 11 57 3 4) 19 = true := by decide +kernel
private theorem M11L57G3H4J20 : (check10ForLg1g9g2 11 57 3 4) 20 = true := by decide +kernel
theorem M11L57G3H4 : check10ForLg1g9 11 57 3 4 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 57 3 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 19) (s := 1) M11L57G3H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 18) (s := 2) M11L57G3H4J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 17) (s := 3) M11L57G3H4J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 16) (s := 4) M11L57G3H4J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 15) (s := 5) M11L57G3H4J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 14) (s := 6) M11L57G3H4J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 13) (s := 7) M11L57G3H4J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 12) (s := 8) M11L57G3H4J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 11) (s := 9) M11L57G3H4J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 10) (s := 10) M11L57G3H4J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 9) (s := 11) M11L57G3H4J11 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 8) (s := 12) M11L57G3H4J12 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 7) (s := 13) M11L57G3H4J13 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 6) (s := 14) M11L57G3H4J14 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 5) (s := 15) M11L57G3H4J15 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 4) (s := 16) M11L57G3H4J16 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 3) (s := 17) M11L57G3H4J17 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 2) (s := 18) M11L57G3H4J18 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 1) (s := 19) M11L57G3H4J19 (rangeStep (f := (check10ForLg1g9g2 11 57 3 4)) (n := 0) (s := 20) M11L57G3H4J20 (rangeEnd (check10ForLg1g9g2 11 57 3 4) 21))))))))))))))))))))
private theorem M11L57G3H5J1 : (check10ForLg1g9g2 11 57 3 5) 1 = true := by decide +kernel
private theorem M11L57G3H5J2 : (check10ForLg1g9g2 11 57 3 5) 2 = true := by decide +kernel
private theorem M11L57G3H5J3 : (check10ForLg1g9g2 11 57 3 5) 3 = true := by decide +kernel
private theorem M11L57G3H5J4 : (check10ForLg1g9g2 11 57 3 5) 4 = true := by decide +kernel
private theorem M11L57G3H5J5 : (check10ForLg1g9g2 11 57 3 5) 5 = true := by decide +kernel
private theorem M11L57G3H5J6 : (check10ForLg1g9g2 11 57 3 5) 6 = true := by decide +kernel
private theorem M11L57G3H5J7 : (check10ForLg1g9g2 11 57 3 5) 7 = true := by decide +kernel
private theorem M11L57G3H5J8 : (check10ForLg1g9g2 11 57 3 5) 8 = true := by decide +kernel
private theorem M11L57G3H5J9 : (check10ForLg1g9g2 11 57 3 5) 9 = true := by decide +kernel
private theorem M11L57G3H5J10 : (check10ForLg1g9g2 11 57 3 5) 10 = true := by decide +kernel
private theorem M11L57G3H5J11 : (check10ForLg1g9g2 11 57 3 5) 11 = true := by decide +kernel
private theorem M11L57G3H5J12 : (check10ForLg1g9g2 11 57 3 5) 12 = true := by decide +kernel
private theorem M11L57G3H5J13 : (check10ForLg1g9g2 11 57 3 5) 13 = true := by decide +kernel
private theorem M11L57G3H5J14 : (check10ForLg1g9g2 11 57 3 5) 14 = true := by decide +kernel
private theorem M11L57G3H5J15 : (check10ForLg1g9g2 11 57 3 5) 15 = true := by decide +kernel
private theorem M11L57G3H5J16 : (check10ForLg1g9g2 11 57 3 5) 16 = true := by decide +kernel
private theorem M11L57G3H5J17 : (check10ForLg1g9g2 11 57 3 5) 17 = true := by decide +kernel
theorem M11L57G3H5 : check10ForLg1g9 11 57 3 5 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 57 3 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 16) (s := 1) M11L57G3H5J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 15) (s := 2) M11L57G3H5J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 14) (s := 3) M11L57G3H5J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 13) (s := 4) M11L57G3H5J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 12) (s := 5) M11L57G3H5J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 11) (s := 6) M11L57G3H5J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 10) (s := 7) M11L57G3H5J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 9) (s := 8) M11L57G3H5J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 8) (s := 9) M11L57G3H5J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 7) (s := 10) M11L57G3H5J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 6) (s := 11) M11L57G3H5J11 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 5) (s := 12) M11L57G3H5J12 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 4) (s := 13) M11L57G3H5J13 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 3) (s := 14) M11L57G3H5J14 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 2) (s := 15) M11L57G3H5J15 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 1) (s := 16) M11L57G3H5J16 (rangeStep (f := (check10ForLg1g9g2 11 57 3 5)) (n := 0) (s := 17) M11L57G3H5J17 (rangeEnd (check10ForLg1g9g2 11 57 3 5) 18)))))))))))))))))
private theorem M11L57G3H6J1 : (check10ForLg1g9g2 11 57 3 6) 1 = true := by decide +kernel
private theorem M11L57G3H6J2 : (check10ForLg1g9g2 11 57 3 6) 2 = true := by decide +kernel
private theorem M11L57G3H6J3 : (check10ForLg1g9g2 11 57 3 6) 3 = true := by decide +kernel
private theorem M11L57G3H6J4 : (check10ForLg1g9g2 11 57 3 6) 4 = true := by decide +kernel
private theorem M11L57G3H6J5 : (check10ForLg1g9g2 11 57 3 6) 5 = true := by decide +kernel
private theorem M11L57G3H6J6 : (check10ForLg1g9g2 11 57 3 6) 6 = true := by decide +kernel
private theorem M11L57G3H6J7 : (check10ForLg1g9g2 11 57 3 6) 7 = true := by decide +kernel
private theorem M11L57G3H6J8 : (check10ForLg1g9g2 11 57 3 6) 8 = true := by decide +kernel
private theorem M11L57G3H6J9 : (check10ForLg1g9g2 11 57 3 6) 9 = true := by decide +kernel
private theorem M11L57G3H6J10 : (check10ForLg1g9g2 11 57 3 6) 10 = true := by decide +kernel
private theorem M11L57G3H6J11 : (check10ForLg1g9g2 11 57 3 6) 11 = true := by decide +kernel
private theorem M11L57G3H6J12 : (check10ForLg1g9g2 11 57 3 6) 12 = true := by decide +kernel
private theorem M11L57G3H6J13 : (check10ForLg1g9g2 11 57 3 6) 13 = true := by decide +kernel
private theorem M11L57G3H6J14 : (check10ForLg1g9g2 11 57 3 6) 14 = true := by decide +kernel
theorem M11L57G3H6 : check10ForLg1g9 11 57 3 6 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 3 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 13) (s := 1) M11L57G3H6J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 12) (s := 2) M11L57G3H6J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 11) (s := 3) M11L57G3H6J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 10) (s := 4) M11L57G3H6J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 9) (s := 5) M11L57G3H6J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 8) (s := 6) M11L57G3H6J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 7) (s := 7) M11L57G3H6J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 6) (s := 8) M11L57G3H6J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 5) (s := 9) M11L57G3H6J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 4) (s := 10) M11L57G3H6J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 3) (s := 11) M11L57G3H6J11 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 2) (s := 12) M11L57G3H6J12 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 1) (s := 13) M11L57G3H6J13 (rangeStep (f := (check10ForLg1g9g2 11 57 3 6)) (n := 0) (s := 14) M11L57G3H6J14 (rangeEnd (check10ForLg1g9g2 11 57 3 6) 15))))))))))))))
private theorem M11L57G3H7J1 : (check10ForLg1g9g2 11 57 3 7) 1 = true := by decide +kernel
private theorem M11L57G3H7J2 : (check10ForLg1g9g2 11 57 3 7) 2 = true := by decide +kernel
private theorem M11L57G3H7J3 : (check10ForLg1g9g2 11 57 3 7) 3 = true := by decide +kernel
private theorem M11L57G3H7J4 : (check10ForLg1g9g2 11 57 3 7) 4 = true := by decide +kernel
private theorem M11L57G3H7J5 : (check10ForLg1g9g2 11 57 3 7) 5 = true := by decide +kernel
private theorem M11L57G3H7J6 : (check10ForLg1g9g2 11 57 3 7) 6 = true := by decide +kernel
private theorem M11L57G3H7J7 : (check10ForLg1g9g2 11 57 3 7) 7 = true := by decide +kernel
private theorem M11L57G3H7J8 : (check10ForLg1g9g2 11 57 3 7) 8 = true := by decide +kernel
private theorem M11L57G3H7J9 : (check10ForLg1g9g2 11 57 3 7) 9 = true := by decide +kernel
private theorem M11L57G3H7J10 : (check10ForLg1g9g2 11 57 3 7) 10 = true := by decide +kernel
private theorem M11L57G3H7J11 : (check10ForLg1g9g2 11 57 3 7) 11 = true := by decide +kernel
theorem M11L57G3H7 : check10ForLg1g9 11 57 3 7 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 3 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 10) (s := 1) M11L57G3H7J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 9) (s := 2) M11L57G3H7J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 8) (s := 3) M11L57G3H7J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 7) (s := 4) M11L57G3H7J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 6) (s := 5) M11L57G3H7J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 5) (s := 6) M11L57G3H7J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 4) (s := 7) M11L57G3H7J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 3) (s := 8) M11L57G3H7J8 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 2) (s := 9) M11L57G3H7J9 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 1) (s := 10) M11L57G3H7J10 (rangeStep (f := (check10ForLg1g9g2 11 57 3 7)) (n := 0) (s := 11) M11L57G3H7J11 (rangeEnd (check10ForLg1g9g2 11 57 3 7) 12)))))))))))
private theorem M11L57G3H8J1 : (check10ForLg1g9g2 11 57 3 8) 1 = true := by decide +kernel
private theorem M11L57G3H8J2 : (check10ForLg1g9g2 11 57 3 8) 2 = true := by decide +kernel
private theorem M11L57G3H8J3 : (check10ForLg1g9g2 11 57 3 8) 3 = true := by decide +kernel
private theorem M11L57G3H8J4 : (check10ForLg1g9g2 11 57 3 8) 4 = true := by decide +kernel
private theorem M11L57G3H8J5 : (check10ForLg1g9g2 11 57 3 8) 5 = true := by decide +kernel
private theorem M11L57G3H8J6 : (check10ForLg1g9g2 11 57 3 8) 6 = true := by decide +kernel
private theorem M11L57G3H8J7 : (check10ForLg1g9g2 11 57 3 8) 7 = true := by decide +kernel
private theorem M11L57G3H8J8 : (check10ForLg1g9g2 11 57 3 8) 8 = true := by decide +kernel
theorem M11L57G3H8 : check10ForLg1g9 11 57 3 8 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 3 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 7) (s := 1) M11L57G3H8J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 6) (s := 2) M11L57G3H8J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 5) (s := 3) M11L57G3H8J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 4) (s := 4) M11L57G3H8J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 3) (s := 5) M11L57G3H8J5 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 2) (s := 6) M11L57G3H8J6 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 1) (s := 7) M11L57G3H8J7 (rangeStep (f := (check10ForLg1g9g2 11 57 3 8)) (n := 0) (s := 8) M11L57G3H8J8 (rangeEnd (check10ForLg1g9g2 11 57 3 8) 9))))))))
private theorem M11L57G3H9J1 : (check10ForLg1g9g2 11 57 3 9) 1 = true := by decide +kernel
private theorem M11L57G3H9J2 : (check10ForLg1g9g2 11 57 3 9) 2 = true := by decide +kernel
private theorem M11L57G3H9J3 : (check10ForLg1g9g2 11 57 3 9) 3 = true := by decide +kernel
private theorem M11L57G3H9J4 : (check10ForLg1g9g2 11 57 3 9) 4 = true := by decide +kernel
private theorem M11L57G3H9J5 : (check10ForLg1g9g2 11 57 3 9) 5 = true := by decide +kernel
theorem M11L57G3H9 : check10ForLg1g9 11 57 3 9 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 3 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 9)) (n := 4) (s := 1) M11L57G3H9J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 9)) (n := 3) (s := 2) M11L57G3H9J2 (rangeStep (f := (check10ForLg1g9g2 11 57 3 9)) (n := 2) (s := 3) M11L57G3H9J3 (rangeStep (f := (check10ForLg1g9g2 11 57 3 9)) (n := 1) (s := 4) M11L57G3H9J4 (rangeStep (f := (check10ForLg1g9g2 11 57 3 9)) (n := 0) (s := 5) M11L57G3H9J5 (rangeEnd (check10ForLg1g9g2 11 57 3 9) 6)))))
private theorem M11L57G3H10J1 : (check10ForLg1g9g2 11 57 3 10) 1 = true := by decide +kernel
private theorem M11L57G3H10J2 : (check10ForLg1g9g2 11 57 3 10) 2 = true := by decide +kernel
theorem M11L57G3H10 : check10ForLg1g9 11 57 3 10 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 3 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 3 10)) (n := 1) (s := 1) M11L57G3H10J1 (rangeStep (f := (check10ForLg1g9g2 11 57 3 10)) (n := 0) (s := 2) M11L57G3H10J2 (rangeEnd (check10ForLg1g9g2 11 57 3 10) 3))
theorem M11L57G3_ok : allRange 1 10 (check10ForLg1g9 11 57 3) = true := by
  change allRangeGo 10 1 (check10ForLg1g9 11 57 3) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 9) (s := 1) M11L57G3H1 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 8) (s := 2) M11L57G3H2 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 7) (s := 3) M11L57G3H3 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 6) (s := 4) M11L57G3H4 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 5) (s := 5) M11L57G3H5 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 4) (s := 6) M11L57G3H6 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 3) (s := 7) M11L57G3H7 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 2) (s := 8) M11L57G3H8 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 1) (s := 9) M11L57G3H9 (rangeStep (f := (check10ForLg1g9 11 57 3)) (n := 0) (s := 10) M11L57G3H10 (rangeEnd (check10ForLg1g9 11 57 3) 11))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G4H1J1 : (check10ForLg1g9g2 11 57 4 1) 1 = true := by decide +kernel
private theorem M11L57G4H1J2 : (check10ForLg1g9g2 11 57 4 1) 2 = true := by decide +kernel
private theorem M11L57G4H1J3 : (check10ForLg1g9g2 11 57 4 1) 3 = true := by decide +kernel
private theorem M11L57G4H1J4 : (check10ForLg1g9g2 11 57 4 1) 4 = true := by decide +kernel
private theorem M11L57G4H1J5 : (check10ForLg1g9g2 11 57 4 1) 5 = true := by decide +kernel
private theorem M11L57G4H1J6 : (check10ForLg1g9g2 11 57 4 1) 6 = true := by decide +kernel
private theorem M11L57G4H1J7 : (check10ForLg1g9g2 11 57 4 1) 7 = true := by decide +kernel
private theorem M11L57G4H1J8 : (check10ForLg1g9g2 11 57 4 1) 8 = true := by decide +kernel
private theorem M11L57G4H1J9 : (check10ForLg1g9g2 11 57 4 1) 9 = true := by decide +kernel
private theorem M11L57G4H1J10 : (check10ForLg1g9g2 11 57 4 1) 10 = true := by decide +kernel
private theorem M11L57G4H1J11 : (check10ForLg1g9g2 11 57 4 1) 11 = true := by decide +kernel
private theorem M11L57G4H1J12 : (check10ForLg1g9g2 11 57 4 1) 12 = true := by decide +kernel
private theorem M11L57G4H1J13 : (check10ForLg1g9g2 11 57 4 1) 13 = true := by decide +kernel
private theorem M11L57G4H1J14 : (check10ForLg1g9g2 11 57 4 1) 14 = true := by decide +kernel
private theorem M11L57G4H1J15 : (check10ForLg1g9g2 11 57 4 1) 15 = true := by decide +kernel
private theorem M11L57G4H1J16 : (check10ForLg1g9g2 11 57 4 1) 16 = true := by decide +kernel
private theorem M11L57G4H1J17 : (check10ForLg1g9g2 11 57 4 1) 17 = true := by decide +kernel
private theorem M11L57G4H1J18 : (check10ForLg1g9g2 11 57 4 1) 18 = true := by decide +kernel
private theorem M11L57G4H1J19 : (check10ForLg1g9g2 11 57 4 1) 19 = true := by decide +kernel
private theorem M11L57G4H1J20 : (check10ForLg1g9g2 11 57 4 1) 20 = true := by decide +kernel
private theorem M11L57G4H1J21 : (check10ForLg1g9g2 11 57 4 1) 21 = true := by decide +kernel
private theorem M11L57G4H1J22 : (check10ForLg1g9g2 11 57 4 1) 22 = true := by decide +kernel
private theorem M11L57G4H1J23 : (check10ForLg1g9g2 11 57 4 1) 23 = true := by decide +kernel
private theorem M11L57G4H1J24 : (check10ForLg1g9g2 11 57 4 1) 24 = true := by decide +kernel
private theorem M11L57G4H1J25 : (check10ForLg1g9g2 11 57 4 1) 25 = true := by decide +kernel
private theorem M11L57G4H1J26 : (check10ForLg1g9g2 11 57 4 1) 26 = true := by decide +kernel
theorem M11L57G4H1 : check10ForLg1g9 11 57 4 1 = true := by
  change allRangeGo 26 1 (check10ForLg1g9g2 11 57 4 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 25) (s := 1) M11L57G4H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 24) (s := 2) M11L57G4H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 23) (s := 3) M11L57G4H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 22) (s := 4) M11L57G4H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 21) (s := 5) M11L57G4H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 20) (s := 6) M11L57G4H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 19) (s := 7) M11L57G4H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 18) (s := 8) M11L57G4H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 17) (s := 9) M11L57G4H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 16) (s := 10) M11L57G4H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 15) (s := 11) M11L57G4H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 14) (s := 12) M11L57G4H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 13) (s := 13) M11L57G4H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 12) (s := 14) M11L57G4H1J14 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 11) (s := 15) M11L57G4H1J15 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 10) (s := 16) M11L57G4H1J16 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 9) (s := 17) M11L57G4H1J17 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 8) (s := 18) M11L57G4H1J18 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 7) (s := 19) M11L57G4H1J19 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 6) (s := 20) M11L57G4H1J20 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 5) (s := 21) M11L57G4H1J21 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 4) (s := 22) M11L57G4H1J22 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 3) (s := 23) M11L57G4H1J23 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 2) (s := 24) M11L57G4H1J24 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 1) (s := 25) M11L57G4H1J25 (rangeStep (f := (check10ForLg1g9g2 11 57 4 1)) (n := 0) (s := 26) M11L57G4H1J26 (rangeEnd (check10ForLg1g9g2 11 57 4 1) 27))))))))))))))))))))))))))
private theorem M11L57G4H2J1 : (check10ForLg1g9g2 11 57 4 2) 1 = true := by decide +kernel
private theorem M11L57G4H2J2 : (check10ForLg1g9g2 11 57 4 2) 2 = true := by decide +kernel
private theorem M11L57G4H2J3 : (check10ForLg1g9g2 11 57 4 2) 3 = true := by decide +kernel
private theorem M11L57G4H2J4 : (check10ForLg1g9g2 11 57 4 2) 4 = true := by decide +kernel
private theorem M11L57G4H2J5 : (check10ForLg1g9g2 11 57 4 2) 5 = true := by decide +kernel
private theorem M11L57G4H2J6 : (check10ForLg1g9g2 11 57 4 2) 6 = true := by decide +kernel
private theorem M11L57G4H2J7 : (check10ForLg1g9g2 11 57 4 2) 7 = true := by decide +kernel
private theorem M11L57G4H2J8 : (check10ForLg1g9g2 11 57 4 2) 8 = true := by decide +kernel
private theorem M11L57G4H2J9 : (check10ForLg1g9g2 11 57 4 2) 9 = true := by decide +kernel
private theorem M11L57G4H2J10 : (check10ForLg1g9g2 11 57 4 2) 10 = true := by decide +kernel
private theorem M11L57G4H2J11 : (check10ForLg1g9g2 11 57 4 2) 11 = true := by decide +kernel
private theorem M11L57G4H2J12 : (check10ForLg1g9g2 11 57 4 2) 12 = true := by decide +kernel
private theorem M11L57G4H2J13 : (check10ForLg1g9g2 11 57 4 2) 13 = true := by decide +kernel
private theorem M11L57G4H2J14 : (check10ForLg1g9g2 11 57 4 2) 14 = true := by decide +kernel
private theorem M11L57G4H2J15 : (check10ForLg1g9g2 11 57 4 2) 15 = true := by decide +kernel
private theorem M11L57G4H2J16 : (check10ForLg1g9g2 11 57 4 2) 16 = true := by decide +kernel
private theorem M11L57G4H2J17 : (check10ForLg1g9g2 11 57 4 2) 17 = true := by decide +kernel
private theorem M11L57G4H2J18 : (check10ForLg1g9g2 11 57 4 2) 18 = true := by decide +kernel
private theorem M11L57G4H2J19 : (check10ForLg1g9g2 11 57 4 2) 19 = true := by decide +kernel
private theorem M11L57G4H2J20 : (check10ForLg1g9g2 11 57 4 2) 20 = true := by decide +kernel
private theorem M11L57G4H2J21 : (check10ForLg1g9g2 11 57 4 2) 21 = true := by decide +kernel
private theorem M11L57G4H2J22 : (check10ForLg1g9g2 11 57 4 2) 22 = true := by decide +kernel
private theorem M11L57G4H2J23 : (check10ForLg1g9g2 11 57 4 2) 23 = true := by decide +kernel
theorem M11L57G4H2 : check10ForLg1g9 11 57 4 2 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 57 4 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 22) (s := 1) M11L57G4H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 21) (s := 2) M11L57G4H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 20) (s := 3) M11L57G4H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 19) (s := 4) M11L57G4H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 18) (s := 5) M11L57G4H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 17) (s := 6) M11L57G4H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 16) (s := 7) M11L57G4H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 15) (s := 8) M11L57G4H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 14) (s := 9) M11L57G4H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 13) (s := 10) M11L57G4H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 12) (s := 11) M11L57G4H2J11 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 11) (s := 12) M11L57G4H2J12 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 10) (s := 13) M11L57G4H2J13 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 9) (s := 14) M11L57G4H2J14 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 8) (s := 15) M11L57G4H2J15 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 7) (s := 16) M11L57G4H2J16 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 6) (s := 17) M11L57G4H2J17 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 5) (s := 18) M11L57G4H2J18 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 4) (s := 19) M11L57G4H2J19 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 3) (s := 20) M11L57G4H2J20 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 2) (s := 21) M11L57G4H2J21 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 1) (s := 22) M11L57G4H2J22 (rangeStep (f := (check10ForLg1g9g2 11 57 4 2)) (n := 0) (s := 23) M11L57G4H2J23 (rangeEnd (check10ForLg1g9g2 11 57 4 2) 24)))))))))))))))))))))))
private theorem M11L57G4H3J1 : (check10ForLg1g9g2 11 57 4 3) 1 = true := by decide +kernel
private theorem M11L57G4H3J2 : (check10ForLg1g9g2 11 57 4 3) 2 = true := by decide +kernel
private theorem M11L57G4H3J3 : (check10ForLg1g9g2 11 57 4 3) 3 = true := by decide +kernel
private theorem M11L57G4H3J4 : (check10ForLg1g9g2 11 57 4 3) 4 = true := by decide +kernel
private theorem M11L57G4H3J5 : (check10ForLg1g9g2 11 57 4 3) 5 = true := by decide +kernel
private theorem M11L57G4H3J6 : (check10ForLg1g9g2 11 57 4 3) 6 = true := by decide +kernel
private theorem M11L57G4H3J7 : (check10ForLg1g9g2 11 57 4 3) 7 = true := by decide +kernel
private theorem M11L57G4H3J8 : (check10ForLg1g9g2 11 57 4 3) 8 = true := by decide +kernel
private theorem M11L57G4H3J9 : (check10ForLg1g9g2 11 57 4 3) 9 = true := by decide +kernel
private theorem M11L57G4H3J10 : (check10ForLg1g9g2 11 57 4 3) 10 = true := by decide +kernel
private theorem M11L57G4H3J11 : (check10ForLg1g9g2 11 57 4 3) 11 = true := by decide +kernel
private theorem M11L57G4H3J12 : (check10ForLg1g9g2 11 57 4 3) 12 = true := by decide +kernel
private theorem M11L57G4H3J13 : (check10ForLg1g9g2 11 57 4 3) 13 = true := by decide +kernel
private theorem M11L57G4H3J14 : (check10ForLg1g9g2 11 57 4 3) 14 = true := by decide +kernel
private theorem M11L57G4H3J15 : (check10ForLg1g9g2 11 57 4 3) 15 = true := by decide +kernel
private theorem M11L57G4H3J16 : (check10ForLg1g9g2 11 57 4 3) 16 = true := by decide +kernel
private theorem M11L57G4H3J17 : (check10ForLg1g9g2 11 57 4 3) 17 = true := by decide +kernel
private theorem M11L57G4H3J18 : (check10ForLg1g9g2 11 57 4 3) 18 = true := by decide +kernel
private theorem M11L57G4H3J19 : (check10ForLg1g9g2 11 57 4 3) 19 = true := by decide +kernel
private theorem M11L57G4H3J20 : (check10ForLg1g9g2 11 57 4 3) 20 = true := by decide +kernel
theorem M11L57G4H3 : check10ForLg1g9 11 57 4 3 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 57 4 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 19) (s := 1) M11L57G4H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 18) (s := 2) M11L57G4H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 17) (s := 3) M11L57G4H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 16) (s := 4) M11L57G4H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 15) (s := 5) M11L57G4H3J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 14) (s := 6) M11L57G4H3J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 13) (s := 7) M11L57G4H3J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 12) (s := 8) M11L57G4H3J8 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 11) (s := 9) M11L57G4H3J9 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 10) (s := 10) M11L57G4H3J10 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 9) (s := 11) M11L57G4H3J11 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 8) (s := 12) M11L57G4H3J12 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 7) (s := 13) M11L57G4H3J13 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 6) (s := 14) M11L57G4H3J14 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 5) (s := 15) M11L57G4H3J15 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 4) (s := 16) M11L57G4H3J16 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 3) (s := 17) M11L57G4H3J17 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 2) (s := 18) M11L57G4H3J18 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 1) (s := 19) M11L57G4H3J19 (rangeStep (f := (check10ForLg1g9g2 11 57 4 3)) (n := 0) (s := 20) M11L57G4H3J20 (rangeEnd (check10ForLg1g9g2 11 57 4 3) 21))))))))))))))))))))
theorem M11L57G4H4 : check10ForLg1g9 11 57 4 4 = true := by decide +kernel
private theorem M11L57G4H5J1 : (check10ForLg1g9g2 11 57 4 5) 1 = true := by decide +kernel
private theorem M11L57G4H5J2 : (check10ForLg1g9g2 11 57 4 5) 2 = true := by decide +kernel
private theorem M11L57G4H5J3 : (check10ForLg1g9g2 11 57 4 5) 3 = true := by decide +kernel
private theorem M11L57G4H5J4 : (check10ForLg1g9g2 11 57 4 5) 4 = true := by decide +kernel
private theorem M11L57G4H5J5 : (check10ForLg1g9g2 11 57 4 5) 5 = true := by decide +kernel
private theorem M11L57G4H5J6 : (check10ForLg1g9g2 11 57 4 5) 6 = true := by decide +kernel
private theorem M11L57G4H5J7 : (check10ForLg1g9g2 11 57 4 5) 7 = true := by decide +kernel
private theorem M11L57G4H5J8 : (check10ForLg1g9g2 11 57 4 5) 8 = true := by decide +kernel
private theorem M11L57G4H5J9 : (check10ForLg1g9g2 11 57 4 5) 9 = true := by decide +kernel
private theorem M11L57G4H5J10 : (check10ForLg1g9g2 11 57 4 5) 10 = true := by decide +kernel
private theorem M11L57G4H5J11 : (check10ForLg1g9g2 11 57 4 5) 11 = true := by decide +kernel
private theorem M11L57G4H5J12 : (check10ForLg1g9g2 11 57 4 5) 12 = true := by decide +kernel
private theorem M11L57G4H5J13 : (check10ForLg1g9g2 11 57 4 5) 13 = true := by decide +kernel
private theorem M11L57G4H5J14 : (check10ForLg1g9g2 11 57 4 5) 14 = true := by decide +kernel
theorem M11L57G4H5 : check10ForLg1g9 11 57 4 5 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 4 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 13) (s := 1) M11L57G4H5J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 12) (s := 2) M11L57G4H5J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 11) (s := 3) M11L57G4H5J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 10) (s := 4) M11L57G4H5J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 9) (s := 5) M11L57G4H5J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 8) (s := 6) M11L57G4H5J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 7) (s := 7) M11L57G4H5J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 6) (s := 8) M11L57G4H5J8 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 5) (s := 9) M11L57G4H5J9 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 4) (s := 10) M11L57G4H5J10 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 3) (s := 11) M11L57G4H5J11 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 2) (s := 12) M11L57G4H5J12 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 1) (s := 13) M11L57G4H5J13 (rangeStep (f := (check10ForLg1g9g2 11 57 4 5)) (n := 0) (s := 14) M11L57G4H5J14 (rangeEnd (check10ForLg1g9g2 11 57 4 5) 15))))))))))))))
private theorem M11L57G4H6J1 : (check10ForLg1g9g2 11 57 4 6) 1 = true := by decide +kernel
private theorem M11L57G4H6J2 : (check10ForLg1g9g2 11 57 4 6) 2 = true := by decide +kernel
private theorem M11L57G4H6J3 : (check10ForLg1g9g2 11 57 4 6) 3 = true := by decide +kernel
private theorem M11L57G4H6J4 : (check10ForLg1g9g2 11 57 4 6) 4 = true := by decide +kernel
private theorem M11L57G4H6J5 : (check10ForLg1g9g2 11 57 4 6) 5 = true := by decide +kernel
private theorem M11L57G4H6J6 : (check10ForLg1g9g2 11 57 4 6) 6 = true := by decide +kernel
private theorem M11L57G4H6J7 : (check10ForLg1g9g2 11 57 4 6) 7 = true := by decide +kernel
private theorem M11L57G4H6J8 : (check10ForLg1g9g2 11 57 4 6) 8 = true := by decide +kernel
private theorem M11L57G4H6J9 : (check10ForLg1g9g2 11 57 4 6) 9 = true := by decide +kernel
private theorem M11L57G4H6J10 : (check10ForLg1g9g2 11 57 4 6) 10 = true := by decide +kernel
private theorem M11L57G4H6J11 : (check10ForLg1g9g2 11 57 4 6) 11 = true := by decide +kernel
theorem M11L57G4H6 : check10ForLg1g9 11 57 4 6 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 4 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 10) (s := 1) M11L57G4H6J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 9) (s := 2) M11L57G4H6J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 8) (s := 3) M11L57G4H6J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 7) (s := 4) M11L57G4H6J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 6) (s := 5) M11L57G4H6J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 5) (s := 6) M11L57G4H6J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 4) (s := 7) M11L57G4H6J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 3) (s := 8) M11L57G4H6J8 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 2) (s := 9) M11L57G4H6J9 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 1) (s := 10) M11L57G4H6J10 (rangeStep (f := (check10ForLg1g9g2 11 57 4 6)) (n := 0) (s := 11) M11L57G4H6J11 (rangeEnd (check10ForLg1g9g2 11 57 4 6) 12)))))))))))
private theorem M11L57G4H7J1 : (check10ForLg1g9g2 11 57 4 7) 1 = true := by decide +kernel
private theorem M11L57G4H7J2 : (check10ForLg1g9g2 11 57 4 7) 2 = true := by decide +kernel
private theorem M11L57G4H7J3 : (check10ForLg1g9g2 11 57 4 7) 3 = true := by decide +kernel
private theorem M11L57G4H7J4 : (check10ForLg1g9g2 11 57 4 7) 4 = true := by decide +kernel
private theorem M11L57G4H7J5 : (check10ForLg1g9g2 11 57 4 7) 5 = true := by decide +kernel
private theorem M11L57G4H7J6 : (check10ForLg1g9g2 11 57 4 7) 6 = true := by decide +kernel
private theorem M11L57G4H7J7 : (check10ForLg1g9g2 11 57 4 7) 7 = true := by decide +kernel
private theorem M11L57G4H7J8 : (check10ForLg1g9g2 11 57 4 7) 8 = true := by decide +kernel
theorem M11L57G4H7 : check10ForLg1g9 11 57 4 7 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 4 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 7) (s := 1) M11L57G4H7J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 6) (s := 2) M11L57G4H7J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 5) (s := 3) M11L57G4H7J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 4) (s := 4) M11L57G4H7J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 3) (s := 5) M11L57G4H7J5 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 2) (s := 6) M11L57G4H7J6 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 1) (s := 7) M11L57G4H7J7 (rangeStep (f := (check10ForLg1g9g2 11 57 4 7)) (n := 0) (s := 8) M11L57G4H7J8 (rangeEnd (check10ForLg1g9g2 11 57 4 7) 9))))))))
private theorem M11L57G4H8J1 : (check10ForLg1g9g2 11 57 4 8) 1 = true := by decide +kernel
private theorem M11L57G4H8J2 : (check10ForLg1g9g2 11 57 4 8) 2 = true := by decide +kernel
private theorem M11L57G4H8J3 : (check10ForLg1g9g2 11 57 4 8) 3 = true := by decide +kernel
private theorem M11L57G4H8J4 : (check10ForLg1g9g2 11 57 4 8) 4 = true := by decide +kernel
private theorem M11L57G4H8J5 : (check10ForLg1g9g2 11 57 4 8) 5 = true := by decide +kernel
theorem M11L57G4H8 : check10ForLg1g9 11 57 4 8 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 4 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 8)) (n := 4) (s := 1) M11L57G4H8J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 8)) (n := 3) (s := 2) M11L57G4H8J2 (rangeStep (f := (check10ForLg1g9g2 11 57 4 8)) (n := 2) (s := 3) M11L57G4H8J3 (rangeStep (f := (check10ForLg1g9g2 11 57 4 8)) (n := 1) (s := 4) M11L57G4H8J4 (rangeStep (f := (check10ForLg1g9g2 11 57 4 8)) (n := 0) (s := 5) M11L57G4H8J5 (rangeEnd (check10ForLg1g9g2 11 57 4 8) 6)))))
private theorem M11L57G4H9J1 : (check10ForLg1g9g2 11 57 4 9) 1 = true := by decide +kernel
private theorem M11L57G4H9J2 : (check10ForLg1g9g2 11 57 4 9) 2 = true := by decide +kernel
theorem M11L57G4H9 : check10ForLg1g9 11 57 4 9 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 4 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 4 9)) (n := 1) (s := 1) M11L57G4H9J1 (rangeStep (f := (check10ForLg1g9g2 11 57 4 9)) (n := 0) (s := 2) M11L57G4H9J2 (rangeEnd (check10ForLg1g9g2 11 57 4 9) 3))
theorem M11L57G4_ok : allRange 1 9 (check10ForLg1g9 11 57 4) = true := by
  change allRangeGo 9 1 (check10ForLg1g9 11 57 4) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 8) (s := 1) M11L57G4H1 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 7) (s := 2) M11L57G4H2 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 6) (s := 3) M11L57G4H3 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 5) (s := 4) M11L57G4H4 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 4) (s := 5) M11L57G4H5 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 3) (s := 6) M11L57G4H6 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 2) (s := 7) M11L57G4H7 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 1) (s := 8) M11L57G4H8 (rangeStep (f := (check10ForLg1g9 11 57 4)) (n := 0) (s := 9) M11L57G4H9 (rangeEnd (check10ForLg1g9 11 57 4) 10)))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G5H1J1 : (check10ForLg1g9g2 11 57 5 1) 1 = true := by decide +kernel
private theorem M11L57G5H1J2 : (check10ForLg1g9g2 11 57 5 1) 2 = true := by decide +kernel
private theorem M11L57G5H1J3 : (check10ForLg1g9g2 11 57 5 1) 3 = true := by decide +kernel
private theorem M11L57G5H1J4 : (check10ForLg1g9g2 11 57 5 1) 4 = true := by decide +kernel
private theorem M11L57G5H1J5 : (check10ForLg1g9g2 11 57 5 1) 5 = true := by decide +kernel
private theorem M11L57G5H1J6 : (check10ForLg1g9g2 11 57 5 1) 6 = true := by decide +kernel
private theorem M11L57G5H1J7 : (check10ForLg1g9g2 11 57 5 1) 7 = true := by decide +kernel
private theorem M11L57G5H1J8 : (check10ForLg1g9g2 11 57 5 1) 8 = true := by decide +kernel
private theorem M11L57G5H1J9 : (check10ForLg1g9g2 11 57 5 1) 9 = true := by decide +kernel
private theorem M11L57G5H1J10 : (check10ForLg1g9g2 11 57 5 1) 10 = true := by decide +kernel
private theorem M11L57G5H1J11 : (check10ForLg1g9g2 11 57 5 1) 11 = true := by decide +kernel
private theorem M11L57G5H1J12 : (check10ForLg1g9g2 11 57 5 1) 12 = true := by decide +kernel
private theorem M11L57G5H1J13 : (check10ForLg1g9g2 11 57 5 1) 13 = true := by decide +kernel
private theorem M11L57G5H1J14 : (check10ForLg1g9g2 11 57 5 1) 14 = true := by decide +kernel
private theorem M11L57G5H1J15 : (check10ForLg1g9g2 11 57 5 1) 15 = true := by decide +kernel
private theorem M11L57G5H1J16 : (check10ForLg1g9g2 11 57 5 1) 16 = true := by decide +kernel
private theorem M11L57G5H1J17 : (check10ForLg1g9g2 11 57 5 1) 17 = true := by decide +kernel
private theorem M11L57G5H1J18 : (check10ForLg1g9g2 11 57 5 1) 18 = true := by decide +kernel
private theorem M11L57G5H1J19 : (check10ForLg1g9g2 11 57 5 1) 19 = true := by decide +kernel
private theorem M11L57G5H1J20 : (check10ForLg1g9g2 11 57 5 1) 20 = true := by decide +kernel
private theorem M11L57G5H1J21 : (check10ForLg1g9g2 11 57 5 1) 21 = true := by decide +kernel
private theorem M11L57G5H1J22 : (check10ForLg1g9g2 11 57 5 1) 22 = true := by decide +kernel
private theorem M11L57G5H1J23 : (check10ForLg1g9g2 11 57 5 1) 23 = true := by decide +kernel
theorem M11L57G5H1 : check10ForLg1g9 11 57 5 1 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 57 5 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 22) (s := 1) M11L57G5H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 21) (s := 2) M11L57G5H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 20) (s := 3) M11L57G5H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 19) (s := 4) M11L57G5H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 18) (s := 5) M11L57G5H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 17) (s := 6) M11L57G5H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 16) (s := 7) M11L57G5H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 15) (s := 8) M11L57G5H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 14) (s := 9) M11L57G5H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 13) (s := 10) M11L57G5H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 12) (s := 11) M11L57G5H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 11) (s := 12) M11L57G5H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 10) (s := 13) M11L57G5H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 9) (s := 14) M11L57G5H1J14 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 8) (s := 15) M11L57G5H1J15 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 7) (s := 16) M11L57G5H1J16 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 6) (s := 17) M11L57G5H1J17 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 5) (s := 18) M11L57G5H1J18 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 4) (s := 19) M11L57G5H1J19 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 3) (s := 20) M11L57G5H1J20 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 2) (s := 21) M11L57G5H1J21 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 1) (s := 22) M11L57G5H1J22 (rangeStep (f := (check10ForLg1g9g2 11 57 5 1)) (n := 0) (s := 23) M11L57G5H1J23 (rangeEnd (check10ForLg1g9g2 11 57 5 1) 24)))))))))))))))))))))))
private theorem M11L57G5H2J1 : (check10ForLg1g9g2 11 57 5 2) 1 = true := by decide +kernel
private theorem M11L57G5H2J2 : (check10ForLg1g9g2 11 57 5 2) 2 = true := by decide +kernel
private theorem M11L57G5H2J3 : (check10ForLg1g9g2 11 57 5 2) 3 = true := by decide +kernel
private theorem M11L57G5H2J4 : (check10ForLg1g9g2 11 57 5 2) 4 = true := by decide +kernel
private theorem M11L57G5H2J5 : (check10ForLg1g9g2 11 57 5 2) 5 = true := by decide +kernel
private theorem M11L57G5H2J6 : (check10ForLg1g9g2 11 57 5 2) 6 = true := by decide +kernel
private theorem M11L57G5H2J7 : (check10ForLg1g9g2 11 57 5 2) 7 = true := by decide +kernel
private theorem M11L57G5H2J8 : (check10ForLg1g9g2 11 57 5 2) 8 = true := by decide +kernel
private theorem M11L57G5H2J9 : (check10ForLg1g9g2 11 57 5 2) 9 = true := by decide +kernel
private theorem M11L57G5H2J10 : (check10ForLg1g9g2 11 57 5 2) 10 = true := by decide +kernel
private theorem M11L57G5H2J11 : (check10ForLg1g9g2 11 57 5 2) 11 = true := by decide +kernel
private theorem M11L57G5H2J12 : (check10ForLg1g9g2 11 57 5 2) 12 = true := by decide +kernel
private theorem M11L57G5H2J13 : (check10ForLg1g9g2 11 57 5 2) 13 = true := by decide +kernel
private theorem M11L57G5H2J14 : (check10ForLg1g9g2 11 57 5 2) 14 = true := by decide +kernel
private theorem M11L57G5H2J15 : (check10ForLg1g9g2 11 57 5 2) 15 = true := by decide +kernel
private theorem M11L57G5H2J16 : (check10ForLg1g9g2 11 57 5 2) 16 = true := by decide +kernel
private theorem M11L57G5H2J17 : (check10ForLg1g9g2 11 57 5 2) 17 = true := by decide +kernel
private theorem M11L57G5H2J18 : (check10ForLg1g9g2 11 57 5 2) 18 = true := by decide +kernel
private theorem M11L57G5H2J19 : (check10ForLg1g9g2 11 57 5 2) 19 = true := by decide +kernel
private theorem M11L57G5H2J20 : (check10ForLg1g9g2 11 57 5 2) 20 = true := by decide +kernel
theorem M11L57G5H2 : check10ForLg1g9 11 57 5 2 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 57 5 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 19) (s := 1) M11L57G5H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 18) (s := 2) M11L57G5H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 17) (s := 3) M11L57G5H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 16) (s := 4) M11L57G5H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 15) (s := 5) M11L57G5H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 14) (s := 6) M11L57G5H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 13) (s := 7) M11L57G5H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 12) (s := 8) M11L57G5H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 11) (s := 9) M11L57G5H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 10) (s := 10) M11L57G5H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 9) (s := 11) M11L57G5H2J11 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 8) (s := 12) M11L57G5H2J12 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 7) (s := 13) M11L57G5H2J13 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 6) (s := 14) M11L57G5H2J14 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 5) (s := 15) M11L57G5H2J15 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 4) (s := 16) M11L57G5H2J16 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 3) (s := 17) M11L57G5H2J17 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 2) (s := 18) M11L57G5H2J18 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 1) (s := 19) M11L57G5H2J19 (rangeStep (f := (check10ForLg1g9g2 11 57 5 2)) (n := 0) (s := 20) M11L57G5H2J20 (rangeEnd (check10ForLg1g9g2 11 57 5 2) 21))))))))))))))))))))
private theorem M11L57G5H3J1 : (check10ForLg1g9g2 11 57 5 3) 1 = true := by decide +kernel
private theorem M11L57G5H3J2 : (check10ForLg1g9g2 11 57 5 3) 2 = true := by decide +kernel
private theorem M11L57G5H3J3 : (check10ForLg1g9g2 11 57 5 3) 3 = true := by decide +kernel
private theorem M11L57G5H3J4 : (check10ForLg1g9g2 11 57 5 3) 4 = true := by decide +kernel
private theorem M11L57G5H3J5 : (check10ForLg1g9g2 11 57 5 3) 5 = true := by decide +kernel
private theorem M11L57G5H3J6 : (check10ForLg1g9g2 11 57 5 3) 6 = true := by decide +kernel
private theorem M11L57G5H3J7 : (check10ForLg1g9g2 11 57 5 3) 7 = true := by decide +kernel
private theorem M11L57G5H3J8 : (check10ForLg1g9g2 11 57 5 3) 8 = true := by decide +kernel
private theorem M11L57G5H3J9 : (check10ForLg1g9g2 11 57 5 3) 9 = true := by decide +kernel
private theorem M11L57G5H3J10 : (check10ForLg1g9g2 11 57 5 3) 10 = true := by decide +kernel
private theorem M11L57G5H3J11 : (check10ForLg1g9g2 11 57 5 3) 11 = true := by decide +kernel
private theorem M11L57G5H3J12 : (check10ForLg1g9g2 11 57 5 3) 12 = true := by decide +kernel
private theorem M11L57G5H3J13 : (check10ForLg1g9g2 11 57 5 3) 13 = true := by decide +kernel
private theorem M11L57G5H3J14 : (check10ForLg1g9g2 11 57 5 3) 14 = true := by decide +kernel
private theorem M11L57G5H3J15 : (check10ForLg1g9g2 11 57 5 3) 15 = true := by decide +kernel
private theorem M11L57G5H3J16 : (check10ForLg1g9g2 11 57 5 3) 16 = true := by decide +kernel
private theorem M11L57G5H3J17 : (check10ForLg1g9g2 11 57 5 3) 17 = true := by decide +kernel
theorem M11L57G5H3 : check10ForLg1g9 11 57 5 3 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 57 5 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 16) (s := 1) M11L57G5H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 15) (s := 2) M11L57G5H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 14) (s := 3) M11L57G5H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 13) (s := 4) M11L57G5H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 12) (s := 5) M11L57G5H3J5 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 11) (s := 6) M11L57G5H3J6 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 10) (s := 7) M11L57G5H3J7 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 9) (s := 8) M11L57G5H3J8 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 8) (s := 9) M11L57G5H3J9 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 7) (s := 10) M11L57G5H3J10 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 6) (s := 11) M11L57G5H3J11 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 5) (s := 12) M11L57G5H3J12 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 4) (s := 13) M11L57G5H3J13 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 3) (s := 14) M11L57G5H3J14 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 2) (s := 15) M11L57G5H3J15 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 1) (s := 16) M11L57G5H3J16 (rangeStep (f := (check10ForLg1g9g2 11 57 5 3)) (n := 0) (s := 17) M11L57G5H3J17 (rangeEnd (check10ForLg1g9g2 11 57 5 3) 18)))))))))))))))))
private theorem M11L57G5H4J1 : (check10ForLg1g9g2 11 57 5 4) 1 = true := by decide +kernel
private theorem M11L57G5H4J2 : (check10ForLg1g9g2 11 57 5 4) 2 = true := by decide +kernel
private theorem M11L57G5H4J3 : (check10ForLg1g9g2 11 57 5 4) 3 = true := by decide +kernel
private theorem M11L57G5H4J4 : (check10ForLg1g9g2 11 57 5 4) 4 = true := by decide +kernel
private theorem M11L57G5H4J5 : (check10ForLg1g9g2 11 57 5 4) 5 = true := by decide +kernel
private theorem M11L57G5H4J6 : (check10ForLg1g9g2 11 57 5 4) 6 = true := by decide +kernel
private theorem M11L57G5H4J7 : (check10ForLg1g9g2 11 57 5 4) 7 = true := by decide +kernel
private theorem M11L57G5H4J8 : (check10ForLg1g9g2 11 57 5 4) 8 = true := by decide +kernel
private theorem M11L57G5H4J9 : (check10ForLg1g9g2 11 57 5 4) 9 = true := by decide +kernel
private theorem M11L57G5H4J10 : (check10ForLg1g9g2 11 57 5 4) 10 = true := by decide +kernel
private theorem M11L57G5H4J11 : (check10ForLg1g9g2 11 57 5 4) 11 = true := by decide +kernel
private theorem M11L57G5H4J12 : (check10ForLg1g9g2 11 57 5 4) 12 = true := by decide +kernel
private theorem M11L57G5H4J13 : (check10ForLg1g9g2 11 57 5 4) 13 = true := by decide +kernel
private theorem M11L57G5H4J14 : (check10ForLg1g9g2 11 57 5 4) 14 = true := by decide +kernel
theorem M11L57G5H4 : check10ForLg1g9 11 57 5 4 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 5 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 13) (s := 1) M11L57G5H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 12) (s := 2) M11L57G5H4J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 11) (s := 3) M11L57G5H4J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 10) (s := 4) M11L57G5H4J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 9) (s := 5) M11L57G5H4J5 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 8) (s := 6) M11L57G5H4J6 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 7) (s := 7) M11L57G5H4J7 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 6) (s := 8) M11L57G5H4J8 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 5) (s := 9) M11L57G5H4J9 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 4) (s := 10) M11L57G5H4J10 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 3) (s := 11) M11L57G5H4J11 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 2) (s := 12) M11L57G5H4J12 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 1) (s := 13) M11L57G5H4J13 (rangeStep (f := (check10ForLg1g9g2 11 57 5 4)) (n := 0) (s := 14) M11L57G5H4J14 (rangeEnd (check10ForLg1g9g2 11 57 5 4) 15))))))))))))))
theorem M11L57G5H5 : check10ForLg1g9 11 57 5 5 = true := by decide +kernel
private theorem M11L57G5H6J1 : (check10ForLg1g9g2 11 57 5 6) 1 = true := by decide +kernel
private theorem M11L57G5H6J2 : (check10ForLg1g9g2 11 57 5 6) 2 = true := by decide +kernel
private theorem M11L57G5H6J3 : (check10ForLg1g9g2 11 57 5 6) 3 = true := by decide +kernel
private theorem M11L57G5H6J4 : (check10ForLg1g9g2 11 57 5 6) 4 = true := by decide +kernel
private theorem M11L57G5H6J5 : (check10ForLg1g9g2 11 57 5 6) 5 = true := by decide +kernel
private theorem M11L57G5H6J6 : (check10ForLg1g9g2 11 57 5 6) 6 = true := by decide +kernel
private theorem M11L57G5H6J7 : (check10ForLg1g9g2 11 57 5 6) 7 = true := by decide +kernel
private theorem M11L57G5H6J8 : (check10ForLg1g9g2 11 57 5 6) 8 = true := by decide +kernel
theorem M11L57G5H6 : check10ForLg1g9 11 57 5 6 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 5 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 7) (s := 1) M11L57G5H6J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 6) (s := 2) M11L57G5H6J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 5) (s := 3) M11L57G5H6J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 4) (s := 4) M11L57G5H6J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 3) (s := 5) M11L57G5H6J5 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 2) (s := 6) M11L57G5H6J6 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 1) (s := 7) M11L57G5H6J7 (rangeStep (f := (check10ForLg1g9g2 11 57 5 6)) (n := 0) (s := 8) M11L57G5H6J8 (rangeEnd (check10ForLg1g9g2 11 57 5 6) 9))))))))
private theorem M11L57G5H7J1 : (check10ForLg1g9g2 11 57 5 7) 1 = true := by decide +kernel
private theorem M11L57G5H7J2 : (check10ForLg1g9g2 11 57 5 7) 2 = true := by decide +kernel
private theorem M11L57G5H7J3 : (check10ForLg1g9g2 11 57 5 7) 3 = true := by decide +kernel
private theorem M11L57G5H7J4 : (check10ForLg1g9g2 11 57 5 7) 4 = true := by decide +kernel
private theorem M11L57G5H7J5 : (check10ForLg1g9g2 11 57 5 7) 5 = true := by decide +kernel
theorem M11L57G5H7 : check10ForLg1g9 11 57 5 7 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 5 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 7)) (n := 4) (s := 1) M11L57G5H7J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 7)) (n := 3) (s := 2) M11L57G5H7J2 (rangeStep (f := (check10ForLg1g9g2 11 57 5 7)) (n := 2) (s := 3) M11L57G5H7J3 (rangeStep (f := (check10ForLg1g9g2 11 57 5 7)) (n := 1) (s := 4) M11L57G5H7J4 (rangeStep (f := (check10ForLg1g9g2 11 57 5 7)) (n := 0) (s := 5) M11L57G5H7J5 (rangeEnd (check10ForLg1g9g2 11 57 5 7) 6)))))
private theorem M11L57G5H8J1 : (check10ForLg1g9g2 11 57 5 8) 1 = true := by decide +kernel
private theorem M11L57G5H8J2 : (check10ForLg1g9g2 11 57 5 8) 2 = true := by decide +kernel
theorem M11L57G5H8 : check10ForLg1g9 11 57 5 8 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 5 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 5 8)) (n := 1) (s := 1) M11L57G5H8J1 (rangeStep (f := (check10ForLg1g9g2 11 57 5 8)) (n := 0) (s := 2) M11L57G5H8J2 (rangeEnd (check10ForLg1g9g2 11 57 5 8) 3))
theorem M11L57G5_ok : allRange 1 8 (check10ForLg1g9 11 57 5) = true := by
  change allRangeGo 8 1 (check10ForLg1g9 11 57 5) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 7) (s := 1) M11L57G5H1 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 6) (s := 2) M11L57G5H2 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 5) (s := 3) M11L57G5H3 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 4) (s := 4) M11L57G5H4 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 3) (s := 5) M11L57G5H5 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 2) (s := 6) M11L57G5H6 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 1) (s := 7) M11L57G5H7 (rangeStep (f := (check10ForLg1g9 11 57 5)) (n := 0) (s := 8) M11L57G5H8 (rangeEnd (check10ForLg1g9 11 57 5) 9))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G6H1J1 : (check10ForLg1g9g2 11 57 6 1) 1 = true := by decide +kernel
private theorem M11L57G6H1J2 : (check10ForLg1g9g2 11 57 6 1) 2 = true := by decide +kernel
private theorem M11L57G6H1J3 : (check10ForLg1g9g2 11 57 6 1) 3 = true := by decide +kernel
private theorem M11L57G6H1J4 : (check10ForLg1g9g2 11 57 6 1) 4 = true := by decide +kernel
private theorem M11L57G6H1J5 : (check10ForLg1g9g2 11 57 6 1) 5 = true := by decide +kernel
private theorem M11L57G6H1J6 : (check10ForLg1g9g2 11 57 6 1) 6 = true := by decide +kernel
private theorem M11L57G6H1J7 : (check10ForLg1g9g2 11 57 6 1) 7 = true := by decide +kernel
private theorem M11L57G6H1J8 : (check10ForLg1g9g2 11 57 6 1) 8 = true := by decide +kernel
private theorem M11L57G6H1J9 : (check10ForLg1g9g2 11 57 6 1) 9 = true := by decide +kernel
private theorem M11L57G6H1J10 : (check10ForLg1g9g2 11 57 6 1) 10 = true := by decide +kernel
private theorem M11L57G6H1J11 : (check10ForLg1g9g2 11 57 6 1) 11 = true := by decide +kernel
private theorem M11L57G6H1J12 : (check10ForLg1g9g2 11 57 6 1) 12 = true := by decide +kernel
private theorem M11L57G6H1J13 : (check10ForLg1g9g2 11 57 6 1) 13 = true := by decide +kernel
private theorem M11L57G6H1J14 : (check10ForLg1g9g2 11 57 6 1) 14 = true := by decide +kernel
private theorem M11L57G6H1J15 : (check10ForLg1g9g2 11 57 6 1) 15 = true := by decide +kernel
private theorem M11L57G6H1J16 : (check10ForLg1g9g2 11 57 6 1) 16 = true := by decide +kernel
private theorem M11L57G6H1J17 : (check10ForLg1g9g2 11 57 6 1) 17 = true := by decide +kernel
private theorem M11L57G6H1J18 : (check10ForLg1g9g2 11 57 6 1) 18 = true := by decide +kernel
private theorem M11L57G6H1J19 : (check10ForLg1g9g2 11 57 6 1) 19 = true := by decide +kernel
private theorem M11L57G6H1J20 : (check10ForLg1g9g2 11 57 6 1) 20 = true := by decide +kernel
theorem M11L57G6H1 : check10ForLg1g9 11 57 6 1 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 57 6 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 19) (s := 1) M11L57G6H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 18) (s := 2) M11L57G6H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 17) (s := 3) M11L57G6H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 16) (s := 4) M11L57G6H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 15) (s := 5) M11L57G6H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 14) (s := 6) M11L57G6H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 13) (s := 7) M11L57G6H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 12) (s := 8) M11L57G6H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 11) (s := 9) M11L57G6H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 10) (s := 10) M11L57G6H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 9) (s := 11) M11L57G6H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 8) (s := 12) M11L57G6H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 7) (s := 13) M11L57G6H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 6) (s := 14) M11L57G6H1J14 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 5) (s := 15) M11L57G6H1J15 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 4) (s := 16) M11L57G6H1J16 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 3) (s := 17) M11L57G6H1J17 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 2) (s := 18) M11L57G6H1J18 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 1) (s := 19) M11L57G6H1J19 (rangeStep (f := (check10ForLg1g9g2 11 57 6 1)) (n := 0) (s := 20) M11L57G6H1J20 (rangeEnd (check10ForLg1g9g2 11 57 6 1) 21))))))))))))))))))))
private theorem M11L57G6H2J1 : (check10ForLg1g9g2 11 57 6 2) 1 = true := by decide +kernel
private theorem M11L57G6H2J2 : (check10ForLg1g9g2 11 57 6 2) 2 = true := by decide +kernel
private theorem M11L57G6H2J3 : (check10ForLg1g9g2 11 57 6 2) 3 = true := by decide +kernel
private theorem M11L57G6H2J4 : (check10ForLg1g9g2 11 57 6 2) 4 = true := by decide +kernel
private theorem M11L57G6H2J5 : (check10ForLg1g9g2 11 57 6 2) 5 = true := by decide +kernel
private theorem M11L57G6H2J6 : (check10ForLg1g9g2 11 57 6 2) 6 = true := by decide +kernel
private theorem M11L57G6H2J7 : (check10ForLg1g9g2 11 57 6 2) 7 = true := by decide +kernel
private theorem M11L57G6H2J8 : (check10ForLg1g9g2 11 57 6 2) 8 = true := by decide +kernel
private theorem M11L57G6H2J9 : (check10ForLg1g9g2 11 57 6 2) 9 = true := by decide +kernel
private theorem M11L57G6H2J10 : (check10ForLg1g9g2 11 57 6 2) 10 = true := by decide +kernel
private theorem M11L57G6H2J11 : (check10ForLg1g9g2 11 57 6 2) 11 = true := by decide +kernel
private theorem M11L57G6H2J12 : (check10ForLg1g9g2 11 57 6 2) 12 = true := by decide +kernel
private theorem M11L57G6H2J13 : (check10ForLg1g9g2 11 57 6 2) 13 = true := by decide +kernel
private theorem M11L57G6H2J14 : (check10ForLg1g9g2 11 57 6 2) 14 = true := by decide +kernel
private theorem M11L57G6H2J15 : (check10ForLg1g9g2 11 57 6 2) 15 = true := by decide +kernel
private theorem M11L57G6H2J16 : (check10ForLg1g9g2 11 57 6 2) 16 = true := by decide +kernel
private theorem M11L57G6H2J17 : (check10ForLg1g9g2 11 57 6 2) 17 = true := by decide +kernel
theorem M11L57G6H2 : check10ForLg1g9 11 57 6 2 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 57 6 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 16) (s := 1) M11L57G6H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 15) (s := 2) M11L57G6H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 14) (s := 3) M11L57G6H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 13) (s := 4) M11L57G6H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 12) (s := 5) M11L57G6H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 11) (s := 6) M11L57G6H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 10) (s := 7) M11L57G6H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 9) (s := 8) M11L57G6H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 8) (s := 9) M11L57G6H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 7) (s := 10) M11L57G6H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 6) (s := 11) M11L57G6H2J11 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 5) (s := 12) M11L57G6H2J12 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 4) (s := 13) M11L57G6H2J13 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 3) (s := 14) M11L57G6H2J14 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 2) (s := 15) M11L57G6H2J15 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 1) (s := 16) M11L57G6H2J16 (rangeStep (f := (check10ForLg1g9g2 11 57 6 2)) (n := 0) (s := 17) M11L57G6H2J17 (rangeEnd (check10ForLg1g9g2 11 57 6 2) 18)))))))))))))))))
private theorem M11L57G6H3J1 : (check10ForLg1g9g2 11 57 6 3) 1 = true := by decide +kernel
private theorem M11L57G6H3J2 : (check10ForLg1g9g2 11 57 6 3) 2 = true := by decide +kernel
private theorem M11L57G6H3J3 : (check10ForLg1g9g2 11 57 6 3) 3 = true := by decide +kernel
private theorem M11L57G6H3J4 : (check10ForLg1g9g2 11 57 6 3) 4 = true := by decide +kernel
private theorem M11L57G6H3J5 : (check10ForLg1g9g2 11 57 6 3) 5 = true := by decide +kernel
private theorem M11L57G6H3J6 : (check10ForLg1g9g2 11 57 6 3) 6 = true := by decide +kernel
private theorem M11L57G6H3J7 : (check10ForLg1g9g2 11 57 6 3) 7 = true := by decide +kernel
private theorem M11L57G6H3J8 : (check10ForLg1g9g2 11 57 6 3) 8 = true := by decide +kernel
private theorem M11L57G6H3J9 : (check10ForLg1g9g2 11 57 6 3) 9 = true := by decide +kernel
private theorem M11L57G6H3J10 : (check10ForLg1g9g2 11 57 6 3) 10 = true := by decide +kernel
private theorem M11L57G6H3J11 : (check10ForLg1g9g2 11 57 6 3) 11 = true := by decide +kernel
private theorem M11L57G6H3J12 : (check10ForLg1g9g2 11 57 6 3) 12 = true := by decide +kernel
private theorem M11L57G6H3J13 : (check10ForLg1g9g2 11 57 6 3) 13 = true := by decide +kernel
private theorem M11L57G6H3J14 : (check10ForLg1g9g2 11 57 6 3) 14 = true := by decide +kernel
theorem M11L57G6H3 : check10ForLg1g9 11 57 6 3 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 6 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 13) (s := 1) M11L57G6H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 12) (s := 2) M11L57G6H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 11) (s := 3) M11L57G6H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 10) (s := 4) M11L57G6H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 9) (s := 5) M11L57G6H3J5 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 8) (s := 6) M11L57G6H3J6 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 7) (s := 7) M11L57G6H3J7 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 6) (s := 8) M11L57G6H3J8 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 5) (s := 9) M11L57G6H3J9 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 4) (s := 10) M11L57G6H3J10 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 3) (s := 11) M11L57G6H3J11 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 2) (s := 12) M11L57G6H3J12 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 1) (s := 13) M11L57G6H3J13 (rangeStep (f := (check10ForLg1g9g2 11 57 6 3)) (n := 0) (s := 14) M11L57G6H3J14 (rangeEnd (check10ForLg1g9g2 11 57 6 3) 15))))))))))))))
private theorem M11L57G6H4J1 : (check10ForLg1g9g2 11 57 6 4) 1 = true := by decide +kernel
private theorem M11L57G6H4J2 : (check10ForLg1g9g2 11 57 6 4) 2 = true := by decide +kernel
private theorem M11L57G6H4J3 : (check10ForLg1g9g2 11 57 6 4) 3 = true := by decide +kernel
private theorem M11L57G6H4J4 : (check10ForLg1g9g2 11 57 6 4) 4 = true := by decide +kernel
private theorem M11L57G6H4J5 : (check10ForLg1g9g2 11 57 6 4) 5 = true := by decide +kernel
private theorem M11L57G6H4J6 : (check10ForLg1g9g2 11 57 6 4) 6 = true := by decide +kernel
private theorem M11L57G6H4J7 : (check10ForLg1g9g2 11 57 6 4) 7 = true := by decide +kernel
private theorem M11L57G6H4J8 : (check10ForLg1g9g2 11 57 6 4) 8 = true := by decide +kernel
private theorem M11L57G6H4J9 : (check10ForLg1g9g2 11 57 6 4) 9 = true := by decide +kernel
private theorem M11L57G6H4J10 : (check10ForLg1g9g2 11 57 6 4) 10 = true := by decide +kernel
private theorem M11L57G6H4J11 : (check10ForLg1g9g2 11 57 6 4) 11 = true := by decide +kernel
theorem M11L57G6H4 : check10ForLg1g9 11 57 6 4 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 6 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 10) (s := 1) M11L57G6H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 9) (s := 2) M11L57G6H4J2 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 8) (s := 3) M11L57G6H4J3 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 7) (s := 4) M11L57G6H4J4 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 6) (s := 5) M11L57G6H4J5 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 5) (s := 6) M11L57G6H4J6 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 4) (s := 7) M11L57G6H4J7 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 3) (s := 8) M11L57G6H4J8 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 2) (s := 9) M11L57G6H4J9 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 1) (s := 10) M11L57G6H4J10 (rangeStep (f := (check10ForLg1g9g2 11 57 6 4)) (n := 0) (s := 11) M11L57G6H4J11 (rangeEnd (check10ForLg1g9g2 11 57 6 4) 12)))))))))))
private theorem M11L57G6H5J1 : (check10ForLg1g9g2 11 57 6 5) 1 = true := by decide +kernel
private theorem M11L57G6H5J2 : (check10ForLg1g9g2 11 57 6 5) 2 = true := by decide +kernel
private theorem M11L57G6H5J3 : (check10ForLg1g9g2 11 57 6 5) 3 = true := by decide +kernel
private theorem M11L57G6H5J4 : (check10ForLg1g9g2 11 57 6 5) 4 = true := by decide +kernel
private theorem M11L57G6H5J5 : (check10ForLg1g9g2 11 57 6 5) 5 = true := by decide +kernel
private theorem M11L57G6H5J6 : (check10ForLg1g9g2 11 57 6 5) 6 = true := by decide +kernel
private theorem M11L57G6H5J7 : (check10ForLg1g9g2 11 57 6 5) 7 = true := by decide +kernel
private theorem M11L57G6H5J8 : (check10ForLg1g9g2 11 57 6 5) 8 = true := by decide +kernel
theorem M11L57G6H5 : check10ForLg1g9 11 57 6 5 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 6 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 7) (s := 1) M11L57G6H5J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 6) (s := 2) M11L57G6H5J2 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 5) (s := 3) M11L57G6H5J3 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 4) (s := 4) M11L57G6H5J4 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 3) (s := 5) M11L57G6H5J5 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 2) (s := 6) M11L57G6H5J6 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 1) (s := 7) M11L57G6H5J7 (rangeStep (f := (check10ForLg1g9g2 11 57 6 5)) (n := 0) (s := 8) M11L57G6H5J8 (rangeEnd (check10ForLg1g9g2 11 57 6 5) 9))))))))
theorem M11L57G6H6 : check10ForLg1g9 11 57 6 6 = true := by decide +kernel
private theorem M11L57G6H7J1 : (check10ForLg1g9g2 11 57 6 7) 1 = true := by decide +kernel
private theorem M11L57G6H7J2 : (check10ForLg1g9g2 11 57 6 7) 2 = true := by decide +kernel
theorem M11L57G6H7 : check10ForLg1g9 11 57 6 7 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 6 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 6 7)) (n := 1) (s := 1) M11L57G6H7J1 (rangeStep (f := (check10ForLg1g9g2 11 57 6 7)) (n := 0) (s := 2) M11L57G6H7J2 (rangeEnd (check10ForLg1g9g2 11 57 6 7) 3))
theorem M11L57G6_ok : allRange 1 7 (check10ForLg1g9 11 57 6) = true := by
  change allRangeGo 7 1 (check10ForLg1g9 11 57 6) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 6) (s := 1) M11L57G6H1 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 5) (s := 2) M11L57G6H2 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 4) (s := 3) M11L57G6H3 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 3) (s := 4) M11L57G6H4 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 2) (s := 5) M11L57G6H5 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 1) (s := 6) M11L57G6H6 (rangeStep (f := (check10ForLg1g9 11 57 6)) (n := 0) (s := 7) M11L57G6H7 (rangeEnd (check10ForLg1g9 11 57 6) 8)))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G7H1J1 : (check10ForLg1g9g2 11 57 7 1) 1 = true := by decide +kernel
private theorem M11L57G7H1J2 : (check10ForLg1g9g2 11 57 7 1) 2 = true := by decide +kernel
private theorem M11L57G7H1J3 : (check10ForLg1g9g2 11 57 7 1) 3 = true := by decide +kernel
private theorem M11L57G7H1J4 : (check10ForLg1g9g2 11 57 7 1) 4 = true := by decide +kernel
private theorem M11L57G7H1J5 : (check10ForLg1g9g2 11 57 7 1) 5 = true := by decide +kernel
private theorem M11L57G7H1J6 : (check10ForLg1g9g2 11 57 7 1) 6 = true := by decide +kernel
private theorem M11L57G7H1J7 : (check10ForLg1g9g2 11 57 7 1) 7 = true := by decide +kernel
private theorem M11L57G7H1J8 : (check10ForLg1g9g2 11 57 7 1) 8 = true := by decide +kernel
private theorem M11L57G7H1J9 : (check10ForLg1g9g2 11 57 7 1) 9 = true := by decide +kernel
private theorem M11L57G7H1J10 : (check10ForLg1g9g2 11 57 7 1) 10 = true := by decide +kernel
private theorem M11L57G7H1J11 : (check10ForLg1g9g2 11 57 7 1) 11 = true := by decide +kernel
private theorem M11L57G7H1J12 : (check10ForLg1g9g2 11 57 7 1) 12 = true := by decide +kernel
private theorem M11L57G7H1J13 : (check10ForLg1g9g2 11 57 7 1) 13 = true := by decide +kernel
private theorem M11L57G7H1J14 : (check10ForLg1g9g2 11 57 7 1) 14 = true := by decide +kernel
private theorem M11L57G7H1J15 : (check10ForLg1g9g2 11 57 7 1) 15 = true := by decide +kernel
private theorem M11L57G7H1J16 : (check10ForLg1g9g2 11 57 7 1) 16 = true := by decide +kernel
private theorem M11L57G7H1J17 : (check10ForLg1g9g2 11 57 7 1) 17 = true := by decide +kernel
theorem M11L57G7H1 : check10ForLg1g9 11 57 7 1 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 57 7 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 16) (s := 1) M11L57G7H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 15) (s := 2) M11L57G7H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 14) (s := 3) M11L57G7H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 13) (s := 4) M11L57G7H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 12) (s := 5) M11L57G7H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 11) (s := 6) M11L57G7H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 10) (s := 7) M11L57G7H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 9) (s := 8) M11L57G7H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 8) (s := 9) M11L57G7H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 7) (s := 10) M11L57G7H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 6) (s := 11) M11L57G7H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 5) (s := 12) M11L57G7H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 4) (s := 13) M11L57G7H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 3) (s := 14) M11L57G7H1J14 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 2) (s := 15) M11L57G7H1J15 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 1) (s := 16) M11L57G7H1J16 (rangeStep (f := (check10ForLg1g9g2 11 57 7 1)) (n := 0) (s := 17) M11L57G7H1J17 (rangeEnd (check10ForLg1g9g2 11 57 7 1) 18)))))))))))))))))
private theorem M11L57G7H2J1 : (check10ForLg1g9g2 11 57 7 2) 1 = true := by decide +kernel
private theorem M11L57G7H2J2 : (check10ForLg1g9g2 11 57 7 2) 2 = true := by decide +kernel
private theorem M11L57G7H2J3 : (check10ForLg1g9g2 11 57 7 2) 3 = true := by decide +kernel
private theorem M11L57G7H2J4 : (check10ForLg1g9g2 11 57 7 2) 4 = true := by decide +kernel
private theorem M11L57G7H2J5 : (check10ForLg1g9g2 11 57 7 2) 5 = true := by decide +kernel
private theorem M11L57G7H2J6 : (check10ForLg1g9g2 11 57 7 2) 6 = true := by decide +kernel
private theorem M11L57G7H2J7 : (check10ForLg1g9g2 11 57 7 2) 7 = true := by decide +kernel
private theorem M11L57G7H2J8 : (check10ForLg1g9g2 11 57 7 2) 8 = true := by decide +kernel
private theorem M11L57G7H2J9 : (check10ForLg1g9g2 11 57 7 2) 9 = true := by decide +kernel
private theorem M11L57G7H2J10 : (check10ForLg1g9g2 11 57 7 2) 10 = true := by decide +kernel
private theorem M11L57G7H2J11 : (check10ForLg1g9g2 11 57 7 2) 11 = true := by decide +kernel
private theorem M11L57G7H2J12 : (check10ForLg1g9g2 11 57 7 2) 12 = true := by decide +kernel
private theorem M11L57G7H2J13 : (check10ForLg1g9g2 11 57 7 2) 13 = true := by decide +kernel
private theorem M11L57G7H2J14 : (check10ForLg1g9g2 11 57 7 2) 14 = true := by decide +kernel
theorem M11L57G7H2 : check10ForLg1g9 11 57 7 2 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 7 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 13) (s := 1) M11L57G7H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 12) (s := 2) M11L57G7H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 11) (s := 3) M11L57G7H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 10) (s := 4) M11L57G7H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 9) (s := 5) M11L57G7H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 8) (s := 6) M11L57G7H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 7) (s := 7) M11L57G7H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 6) (s := 8) M11L57G7H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 5) (s := 9) M11L57G7H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 4) (s := 10) M11L57G7H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 3) (s := 11) M11L57G7H2J11 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 2) (s := 12) M11L57G7H2J12 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 1) (s := 13) M11L57G7H2J13 (rangeStep (f := (check10ForLg1g9g2 11 57 7 2)) (n := 0) (s := 14) M11L57G7H2J14 (rangeEnd (check10ForLg1g9g2 11 57 7 2) 15))))))))))))))
private theorem M11L57G7H3J1 : (check10ForLg1g9g2 11 57 7 3) 1 = true := by decide +kernel
private theorem M11L57G7H3J2 : (check10ForLg1g9g2 11 57 7 3) 2 = true := by decide +kernel
private theorem M11L57G7H3J3 : (check10ForLg1g9g2 11 57 7 3) 3 = true := by decide +kernel
private theorem M11L57G7H3J4 : (check10ForLg1g9g2 11 57 7 3) 4 = true := by decide +kernel
private theorem M11L57G7H3J5 : (check10ForLg1g9g2 11 57 7 3) 5 = true := by decide +kernel
private theorem M11L57G7H3J6 : (check10ForLg1g9g2 11 57 7 3) 6 = true := by decide +kernel
private theorem M11L57G7H3J7 : (check10ForLg1g9g2 11 57 7 3) 7 = true := by decide +kernel
private theorem M11L57G7H3J8 : (check10ForLg1g9g2 11 57 7 3) 8 = true := by decide +kernel
private theorem M11L57G7H3J9 : (check10ForLg1g9g2 11 57 7 3) 9 = true := by decide +kernel
private theorem M11L57G7H3J10 : (check10ForLg1g9g2 11 57 7 3) 10 = true := by decide +kernel
private theorem M11L57G7H3J11 : (check10ForLg1g9g2 11 57 7 3) 11 = true := by decide +kernel
theorem M11L57G7H3 : check10ForLg1g9 11 57 7 3 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 7 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 10) (s := 1) M11L57G7H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 9) (s := 2) M11L57G7H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 8) (s := 3) M11L57G7H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 7) (s := 4) M11L57G7H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 6) (s := 5) M11L57G7H3J5 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 5) (s := 6) M11L57G7H3J6 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 4) (s := 7) M11L57G7H3J7 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 3) (s := 8) M11L57G7H3J8 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 2) (s := 9) M11L57G7H3J9 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 1) (s := 10) M11L57G7H3J10 (rangeStep (f := (check10ForLg1g9g2 11 57 7 3)) (n := 0) (s := 11) M11L57G7H3J11 (rangeEnd (check10ForLg1g9g2 11 57 7 3) 12)))))))))))
private theorem M11L57G7H4J1 : (check10ForLg1g9g2 11 57 7 4) 1 = true := by decide +kernel
private theorem M11L57G7H4J2 : (check10ForLg1g9g2 11 57 7 4) 2 = true := by decide +kernel
private theorem M11L57G7H4J3 : (check10ForLg1g9g2 11 57 7 4) 3 = true := by decide +kernel
private theorem M11L57G7H4J4 : (check10ForLg1g9g2 11 57 7 4) 4 = true := by decide +kernel
private theorem M11L57G7H4J5 : (check10ForLg1g9g2 11 57 7 4) 5 = true := by decide +kernel
private theorem M11L57G7H4J6 : (check10ForLg1g9g2 11 57 7 4) 6 = true := by decide +kernel
private theorem M11L57G7H4J7 : (check10ForLg1g9g2 11 57 7 4) 7 = true := by decide +kernel
private theorem M11L57G7H4J8 : (check10ForLg1g9g2 11 57 7 4) 8 = true := by decide +kernel
theorem M11L57G7H4 : check10ForLg1g9 11 57 7 4 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 7 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 7) (s := 1) M11L57G7H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 6) (s := 2) M11L57G7H4J2 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 5) (s := 3) M11L57G7H4J3 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 4) (s := 4) M11L57G7H4J4 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 3) (s := 5) M11L57G7H4J5 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 2) (s := 6) M11L57G7H4J6 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 1) (s := 7) M11L57G7H4J7 (rangeStep (f := (check10ForLg1g9g2 11 57 7 4)) (n := 0) (s := 8) M11L57G7H4J8 (rangeEnd (check10ForLg1g9g2 11 57 7 4) 9))))))))
private theorem M11L57G7H5J1 : (check10ForLg1g9g2 11 57 7 5) 1 = true := by decide +kernel
private theorem M11L57G7H5J2 : (check10ForLg1g9g2 11 57 7 5) 2 = true := by decide +kernel
private theorem M11L57G7H5J3 : (check10ForLg1g9g2 11 57 7 5) 3 = true := by decide +kernel
private theorem M11L57G7H5J4 : (check10ForLg1g9g2 11 57 7 5) 4 = true := by decide +kernel
private theorem M11L57G7H5J5 : (check10ForLg1g9g2 11 57 7 5) 5 = true := by decide +kernel
theorem M11L57G7H5 : check10ForLg1g9 11 57 7 5 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 7 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 5)) (n := 4) (s := 1) M11L57G7H5J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 5)) (n := 3) (s := 2) M11L57G7H5J2 (rangeStep (f := (check10ForLg1g9g2 11 57 7 5)) (n := 2) (s := 3) M11L57G7H5J3 (rangeStep (f := (check10ForLg1g9g2 11 57 7 5)) (n := 1) (s := 4) M11L57G7H5J4 (rangeStep (f := (check10ForLg1g9g2 11 57 7 5)) (n := 0) (s := 5) M11L57G7H5J5 (rangeEnd (check10ForLg1g9g2 11 57 7 5) 6)))))
private theorem M11L57G7H6J1 : (check10ForLg1g9g2 11 57 7 6) 1 = true := by decide +kernel
private theorem M11L57G7H6J2 : (check10ForLg1g9g2 11 57 7 6) 2 = true := by decide +kernel
theorem M11L57G7H6 : check10ForLg1g9 11 57 7 6 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 7 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 7 6)) (n := 1) (s := 1) M11L57G7H6J1 (rangeStep (f := (check10ForLg1g9g2 11 57 7 6)) (n := 0) (s := 2) M11L57G7H6J2 (rangeEnd (check10ForLg1g9g2 11 57 7 6) 3))
theorem M11L57G7_ok : allRange 1 6 (check10ForLg1g9 11 57 7) = true := by
  change allRangeGo 6 1 (check10ForLg1g9 11 57 7) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 5) (s := 1) M11L57G7H1 (rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 4) (s := 2) M11L57G7H2 (rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 3) (s := 3) M11L57G7H3 (rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 2) (s := 4) M11L57G7H4 (rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 1) (s := 5) M11L57G7H5 (rangeStep (f := (check10ForLg1g9 11 57 7)) (n := 0) (s := 6) M11L57G7H6 (rangeEnd (check10ForLg1g9 11 57 7) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G8H1J1 : (check10ForLg1g9g2 11 57 8 1) 1 = true := by decide +kernel
private theorem M11L57G8H1J2 : (check10ForLg1g9g2 11 57 8 1) 2 = true := by decide +kernel
private theorem M11L57G8H1J3 : (check10ForLg1g9g2 11 57 8 1) 3 = true := by decide +kernel
private theorem M11L57G8H1J4 : (check10ForLg1g9g2 11 57 8 1) 4 = true := by decide +kernel
private theorem M11L57G8H1J5 : (check10ForLg1g9g2 11 57 8 1) 5 = true := by decide +kernel
private theorem M11L57G8H1J6 : (check10ForLg1g9g2 11 57 8 1) 6 = true := by decide +kernel
private theorem M11L57G8H1J7 : (check10ForLg1g9g2 11 57 8 1) 7 = true := by decide +kernel
private theorem M11L57G8H1J8 : (check10ForLg1g9g2 11 57 8 1) 8 = true := by decide +kernel
private theorem M11L57G8H1J9 : (check10ForLg1g9g2 11 57 8 1) 9 = true := by decide +kernel
private theorem M11L57G8H1J10 : (check10ForLg1g9g2 11 57 8 1) 10 = true := by decide +kernel
private theorem M11L57G8H1J11 : (check10ForLg1g9g2 11 57 8 1) 11 = true := by decide +kernel
private theorem M11L57G8H1J12 : (check10ForLg1g9g2 11 57 8 1) 12 = true := by decide +kernel
private theorem M11L57G8H1J13 : (check10ForLg1g9g2 11 57 8 1) 13 = true := by decide +kernel
private theorem M11L57G8H1J14 : (check10ForLg1g9g2 11 57 8 1) 14 = true := by decide +kernel
theorem M11L57G8H1 : check10ForLg1g9 11 57 8 1 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 57 8 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 13) (s := 1) M11L57G8H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 12) (s := 2) M11L57G8H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 11) (s := 3) M11L57G8H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 10) (s := 4) M11L57G8H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 9) (s := 5) M11L57G8H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 8) (s := 6) M11L57G8H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 7) (s := 7) M11L57G8H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 6) (s := 8) M11L57G8H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 5) (s := 9) M11L57G8H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 4) (s := 10) M11L57G8H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 3) (s := 11) M11L57G8H1J11 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 2) (s := 12) M11L57G8H1J12 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 1) (s := 13) M11L57G8H1J13 (rangeStep (f := (check10ForLg1g9g2 11 57 8 1)) (n := 0) (s := 14) M11L57G8H1J14 (rangeEnd (check10ForLg1g9g2 11 57 8 1) 15))))))))))))))
private theorem M11L57G8H2J1 : (check10ForLg1g9g2 11 57 8 2) 1 = true := by decide +kernel
private theorem M11L57G8H2J2 : (check10ForLg1g9g2 11 57 8 2) 2 = true := by decide +kernel
private theorem M11L57G8H2J3 : (check10ForLg1g9g2 11 57 8 2) 3 = true := by decide +kernel
private theorem M11L57G8H2J4 : (check10ForLg1g9g2 11 57 8 2) 4 = true := by decide +kernel
private theorem M11L57G8H2J5 : (check10ForLg1g9g2 11 57 8 2) 5 = true := by decide +kernel
private theorem M11L57G8H2J6 : (check10ForLg1g9g2 11 57 8 2) 6 = true := by decide +kernel
private theorem M11L57G8H2J7 : (check10ForLg1g9g2 11 57 8 2) 7 = true := by decide +kernel
private theorem M11L57G8H2J8 : (check10ForLg1g9g2 11 57 8 2) 8 = true := by decide +kernel
private theorem M11L57G8H2J9 : (check10ForLg1g9g2 11 57 8 2) 9 = true := by decide +kernel
private theorem M11L57G8H2J10 : (check10ForLg1g9g2 11 57 8 2) 10 = true := by decide +kernel
private theorem M11L57G8H2J11 : (check10ForLg1g9g2 11 57 8 2) 11 = true := by decide +kernel
theorem M11L57G8H2 : check10ForLg1g9 11 57 8 2 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 8 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 10) (s := 1) M11L57G8H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 9) (s := 2) M11L57G8H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 8) (s := 3) M11L57G8H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 7) (s := 4) M11L57G8H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 6) (s := 5) M11L57G8H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 5) (s := 6) M11L57G8H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 4) (s := 7) M11L57G8H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 3) (s := 8) M11L57G8H2J8 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 2) (s := 9) M11L57G8H2J9 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 1) (s := 10) M11L57G8H2J10 (rangeStep (f := (check10ForLg1g9g2 11 57 8 2)) (n := 0) (s := 11) M11L57G8H2J11 (rangeEnd (check10ForLg1g9g2 11 57 8 2) 12)))))))))))
private theorem M11L57G8H3J1 : (check10ForLg1g9g2 11 57 8 3) 1 = true := by decide +kernel
private theorem M11L57G8H3J2 : (check10ForLg1g9g2 11 57 8 3) 2 = true := by decide +kernel
private theorem M11L57G8H3J3 : (check10ForLg1g9g2 11 57 8 3) 3 = true := by decide +kernel
private theorem M11L57G8H3J4 : (check10ForLg1g9g2 11 57 8 3) 4 = true := by decide +kernel
private theorem M11L57G8H3J5 : (check10ForLg1g9g2 11 57 8 3) 5 = true := by decide +kernel
private theorem M11L57G8H3J6 : (check10ForLg1g9g2 11 57 8 3) 6 = true := by decide +kernel
private theorem M11L57G8H3J7 : (check10ForLg1g9g2 11 57 8 3) 7 = true := by decide +kernel
private theorem M11L57G8H3J8 : (check10ForLg1g9g2 11 57 8 3) 8 = true := by decide +kernel
theorem M11L57G8H3 : check10ForLg1g9 11 57 8 3 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 8 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 7) (s := 1) M11L57G8H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 6) (s := 2) M11L57G8H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 5) (s := 3) M11L57G8H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 4) (s := 4) M11L57G8H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 3) (s := 5) M11L57G8H3J5 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 2) (s := 6) M11L57G8H3J6 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 1) (s := 7) M11L57G8H3J7 (rangeStep (f := (check10ForLg1g9g2 11 57 8 3)) (n := 0) (s := 8) M11L57G8H3J8 (rangeEnd (check10ForLg1g9g2 11 57 8 3) 9))))))))
private theorem M11L57G8H4J1 : (check10ForLg1g9g2 11 57 8 4) 1 = true := by decide +kernel
private theorem M11L57G8H4J2 : (check10ForLg1g9g2 11 57 8 4) 2 = true := by decide +kernel
private theorem M11L57G8H4J3 : (check10ForLg1g9g2 11 57 8 4) 3 = true := by decide +kernel
private theorem M11L57G8H4J4 : (check10ForLg1g9g2 11 57 8 4) 4 = true := by decide +kernel
private theorem M11L57G8H4J5 : (check10ForLg1g9g2 11 57 8 4) 5 = true := by decide +kernel
theorem M11L57G8H4 : check10ForLg1g9 11 57 8 4 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 8 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 8 4)) (n := 4) (s := 1) M11L57G8H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 8 4)) (n := 3) (s := 2) M11L57G8H4J2 (rangeStep (f := (check10ForLg1g9g2 11 57 8 4)) (n := 2) (s := 3) M11L57G8H4J3 (rangeStep (f := (check10ForLg1g9g2 11 57 8 4)) (n := 1) (s := 4) M11L57G8H4J4 (rangeStep (f := (check10ForLg1g9g2 11 57 8 4)) (n := 0) (s := 5) M11L57G8H4J5 (rangeEnd (check10ForLg1g9g2 11 57 8 4) 6)))))
private theorem M11L57G8H5J1 : (check10ForLg1g9g2 11 57 8 5) 1 = true := by decide +kernel
private theorem M11L57G8H5J2 : (check10ForLg1g9g2 11 57 8 5) 2 = true := by decide +kernel
theorem M11L57G8H5 : check10ForLg1g9 11 57 8 5 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 8 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 8 5)) (n := 1) (s := 1) M11L57G8H5J1 (rangeStep (f := (check10ForLg1g9g2 11 57 8 5)) (n := 0) (s := 2) M11L57G8H5J2 (rangeEnd (check10ForLg1g9g2 11 57 8 5) 3))
theorem M11L57G8_ok : allRange 1 5 (check10ForLg1g9 11 57 8) = true := by
  change allRangeGo 5 1 (check10ForLg1g9 11 57 8) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 8)) (n := 4) (s := 1) M11L57G8H1 (rangeStep (f := (check10ForLg1g9 11 57 8)) (n := 3) (s := 2) M11L57G8H2 (rangeStep (f := (check10ForLg1g9 11 57 8)) (n := 2) (s := 3) M11L57G8H3 (rangeStep (f := (check10ForLg1g9 11 57 8)) (n := 1) (s := 4) M11L57G8H4 (rangeStep (f := (check10ForLg1g9 11 57 8)) (n := 0) (s := 5) M11L57G8H5 (rangeEnd (check10ForLg1g9 11 57 8) 6)))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem M11L57G9H1J1 : (check10ForLg1g9g2 11 57 9 1) 1 = true := by decide +kernel
private theorem M11L57G9H1J2 : (check10ForLg1g9g2 11 57 9 1) 2 = true := by decide +kernel
private theorem M11L57G9H1J3 : (check10ForLg1g9g2 11 57 9 1) 3 = true := by decide +kernel
private theorem M11L57G9H1J4 : (check10ForLg1g9g2 11 57 9 1) 4 = true := by decide +kernel
private theorem M11L57G9H1J5 : (check10ForLg1g9g2 11 57 9 1) 5 = true := by decide +kernel
private theorem M11L57G9H1J6 : (check10ForLg1g9g2 11 57 9 1) 6 = true := by decide +kernel
private theorem M11L57G9H1J7 : (check10ForLg1g9g2 11 57 9 1) 7 = true := by decide +kernel
private theorem M11L57G9H1J8 : (check10ForLg1g9g2 11 57 9 1) 8 = true := by decide +kernel
private theorem M11L57G9H1J9 : (check10ForLg1g9g2 11 57 9 1) 9 = true := by decide +kernel
private theorem M11L57G9H1J10 : (check10ForLg1g9g2 11 57 9 1) 10 = true := by decide +kernel
private theorem M11L57G9H1J11 : (check10ForLg1g9g2 11 57 9 1) 11 = true := by decide +kernel
theorem M11L57G9H1 : check10ForLg1g9 11 57 9 1 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 57 9 1) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 10) (s := 1) M11L57G9H1J1 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 9) (s := 2) M11L57G9H1J2 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 8) (s := 3) M11L57G9H1J3 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 7) (s := 4) M11L57G9H1J4 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 6) (s := 5) M11L57G9H1J5 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 5) (s := 6) M11L57G9H1J6 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 4) (s := 7) M11L57G9H1J7 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 3) (s := 8) M11L57G9H1J8 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 2) (s := 9) M11L57G9H1J9 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 1) (s := 10) M11L57G9H1J10 (rangeStep (f := (check10ForLg1g9g2 11 57 9 1)) (n := 0) (s := 11) M11L57G9H1J11 (rangeEnd (check10ForLg1g9g2 11 57 9 1) 12)))))))))))
private theorem M11L57G9H2J1 : (check10ForLg1g9g2 11 57 9 2) 1 = true := by decide +kernel
private theorem M11L57G9H2J2 : (check10ForLg1g9g2 11 57 9 2) 2 = true := by decide +kernel
private theorem M11L57G9H2J3 : (check10ForLg1g9g2 11 57 9 2) 3 = true := by decide +kernel
private theorem M11L57G9H2J4 : (check10ForLg1g9g2 11 57 9 2) 4 = true := by decide +kernel
private theorem M11L57G9H2J5 : (check10ForLg1g9g2 11 57 9 2) 5 = true := by decide +kernel
private theorem M11L57G9H2J6 : (check10ForLg1g9g2 11 57 9 2) 6 = true := by decide +kernel
private theorem M11L57G9H2J7 : (check10ForLg1g9g2 11 57 9 2) 7 = true := by decide +kernel
private theorem M11L57G9H2J8 : (check10ForLg1g9g2 11 57 9 2) 8 = true := by decide +kernel
theorem M11L57G9H2 : check10ForLg1g9 11 57 9 2 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 57 9 2) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 7) (s := 1) M11L57G9H2J1 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 6) (s := 2) M11L57G9H2J2 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 5) (s := 3) M11L57G9H2J3 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 4) (s := 4) M11L57G9H2J4 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 3) (s := 5) M11L57G9H2J5 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 2) (s := 6) M11L57G9H2J6 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 1) (s := 7) M11L57G9H2J7 (rangeStep (f := (check10ForLg1g9g2 11 57 9 2)) (n := 0) (s := 8) M11L57G9H2J8 (rangeEnd (check10ForLg1g9g2 11 57 9 2) 9))))))))
private theorem M11L57G9H3J1 : (check10ForLg1g9g2 11 57 9 3) 1 = true := by decide +kernel
private theorem M11L57G9H3J2 : (check10ForLg1g9g2 11 57 9 3) 2 = true := by decide +kernel
private theorem M11L57G9H3J3 : (check10ForLg1g9g2 11 57 9 3) 3 = true := by decide +kernel
private theorem M11L57G9H3J4 : (check10ForLg1g9g2 11 57 9 3) 4 = true := by decide +kernel
private theorem M11L57G9H3J5 : (check10ForLg1g9g2 11 57 9 3) 5 = true := by decide +kernel
theorem M11L57G9H3 : check10ForLg1g9 11 57 9 3 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 57 9 3) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 9 3)) (n := 4) (s := 1) M11L57G9H3J1 (rangeStep (f := (check10ForLg1g9g2 11 57 9 3)) (n := 3) (s := 2) M11L57G9H3J2 (rangeStep (f := (check10ForLg1g9g2 11 57 9 3)) (n := 2) (s := 3) M11L57G9H3J3 (rangeStep (f := (check10ForLg1g9g2 11 57 9 3)) (n := 1) (s := 4) M11L57G9H3J4 (rangeStep (f := (check10ForLg1g9g2 11 57 9 3)) (n := 0) (s := 5) M11L57G9H3J5 (rangeEnd (check10ForLg1g9g2 11 57 9 3) 6)))))
private theorem M11L57G9H4J1 : (check10ForLg1g9g2 11 57 9 4) 1 = true := by decide +kernel
private theorem M11L57G9H4J2 : (check10ForLg1g9g2 11 57 9 4) 2 = true := by decide +kernel
theorem M11L57G9H4 : check10ForLg1g9 11 57 9 4 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 57 9 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 57 9 4)) (n := 1) (s := 1) M11L57G9H4J1 (rangeStep (f := (check10ForLg1g9g2 11 57 9 4)) (n := 0) (s := 2) M11L57G9H4J2 (rangeEnd (check10ForLg1g9g2 11 57 9 4) 3))
theorem M11L57G9_ok : allRange 1 4 (check10ForLg1g9 11 57 9) = true := by
  change allRangeGo 4 1 (check10ForLg1g9 11 57 9) = true
  exact rangeStep (f := (check10ForLg1g9 11 57 9)) (n := 3) (s := 1) M11L57G9H1 (rangeStep (f := (check10ForLg1g9 11 57 9)) (n := 2) (s := 2) M11L57G9H2 (rangeStep (f := (check10ForLg1g9 11 57 9)) (n := 1) (s := 3) M11L57G9H3 (rangeStep (f := (check10ForLg1g9 11 57 9)) (n := 0) (s := 4) M11L57G9H4 (rangeEnd (check10ForLg1g9 11 57 9) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G1H1_half : (if 1 < 1 then check10ForLg1g9 11 60 1 1 else true) = true := by rfl
theorem M11L60G1H2 : check10ForLg1g9 11 60 1 2 = true := by decide +kernel
theorem M11L60G1H2_half : (if 1 < 2 then check10ForLg1g9 11 60 1 2 else true) = true := by exact M11L60G1H2
theorem M11L60G1H3 : check10ForLg1g9 11 60 1 3 = true := by decide +kernel
theorem M11L60G1H3_half : (if 1 < 3 then check10ForLg1g9 11 60 1 3 else true) = true := by exact M11L60G1H3
theorem M11L60G1H4 : check10ForLg1g9 11 60 1 4 = true := by decide +kernel
theorem M11L60G1H4_half : (if 1 < 4 then check10ForLg1g9 11 60 1 4 else true) = true := by exact M11L60G1H4
theorem M11L60G1H5 : check10ForLg1g9 11 60 1 5 = true := by decide +kernel
theorem M11L60G1H5_half : (if 1 < 5 then check10ForLg1g9 11 60 1 5 else true) = true := by exact M11L60G1H5
theorem M11L60G1H6 : check10ForLg1g9 11 60 1 6 = true := by decide +kernel
theorem M11L60G1H6_half : (if 1 < 6 then check10ForLg1g9 11 60 1 6 else true) = true := by exact M11L60G1H6
theorem M11L60G1H7 : check10ForLg1g9 11 60 1 7 = true := by decide +kernel
theorem M11L60G1H7_half : (if 1 < 7 then check10ForLg1g9 11 60 1 7 else true) = true := by exact M11L60G1H7
theorem M11L60G1H8 : check10ForLg1g9 11 60 1 8 = true := by decide +kernel
theorem M11L60G1H8_half : (if 1 < 8 then check10ForLg1g9 11 60 1 8 else true) = true := by exact M11L60G1H8
theorem M11L60G1H9 : check10ForLg1g9 11 60 1 9 = true := by decide +kernel
theorem M11L60G1H9_half : (if 1 < 9 then check10ForLg1g9 11 60 1 9 else true) = true := by exact M11L60G1H9
theorem M11L60G1H10 : check10ForLg1g9 11 60 1 10 = true := by decide +kernel
theorem M11L60G1H10_half : (if 1 < 10 then check10ForLg1g9 11 60 1 10 else true) = true := by exact M11L60G1H10
theorem M11L60G1H11 : check10ForLg1g9 11 60 1 11 = true := by decide +kernel
theorem M11L60G1H11_half : (if 1 < 11 then check10ForLg1g9 11 60 1 11 else true) = true := by exact M11L60G1H11
theorem M11L60G1H12 : check10ForLg1g9 11 60 1 12 = true := by decide +kernel
theorem M11L60G1H12_half : (if 1 < 12 then check10ForLg1g9 11 60 1 12 else true) = true := by exact M11L60G1H12
theorem M11L60G1H13 : check10ForLg1g9 11 60 1 13 = true := by decide +kernel
theorem M11L60G1H13_half : (if 1 < 13 then check10ForLg1g9 11 60 1 13 else true) = true := by exact M11L60G1H13
theorem M11L60G1H14 : check10ForLg1g9 11 60 1 14 = true := by decide +kernel
theorem M11L60G1H14_half : (if 1 < 14 then check10ForLg1g9 11 60 1 14 else true) = true := by exact M11L60G1H14
theorem M11L60G1H15 : check10ForLg1g9 11 60 1 15 = true := by decide +kernel
theorem M11L60G1H15_half : (if 1 < 15 then check10ForLg1g9 11 60 1 15 else true) = true := by exact M11L60G1H15
theorem M11L60G1H16 : check10ForLg1g9 11 60 1 16 = true := by decide +kernel
theorem M11L60G1H16_half : (if 1 < 16 then check10ForLg1g9 11 60 1 16 else true) = true := by exact M11L60G1H16
theorem M11L60G1H17 : check10ForLg1g9 11 60 1 17 = true := by decide +kernel
theorem M11L60G1H17_half : (if 1 < 17 then check10ForLg1g9 11 60 1 17 else true) = true := by exact M11L60G1H17
theorem M11L60G1H18 : check10ForLg1g9 11 60 1 18 = true := by decide +kernel
theorem M11L60G1H18_half : (if 1 < 18 then check10ForLg1g9 11 60 1 18 else true) = true := by exact M11L60G1H18
theorem M11L60G1_ok : allRange 1 18 (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true) = true := by
  change allRangeGo 18 1 (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 17) (s := 1) M11L60G1H1_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 16) (s := 2) M11L60G1H2_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 15) (s := 3) M11L60G1H3_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 14) (s := 4) M11L60G1H4_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 13) (s := 5) M11L60G1H5_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 12) (s := 6) M11L60G1H6_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 11) (s := 7) M11L60G1H7_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 10) (s := 8) M11L60G1H8_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 9) (s := 9) M11L60G1H9_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 8) (s := 10) M11L60G1H10_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 7) (s := 11) M11L60G1H11_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 6) (s := 12) M11L60G1H12_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 5) (s := 13) M11L60G1H13_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 4) (s := 14) M11L60G1H14_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 3) (s := 15) M11L60G1H15_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 2) (s := 16) M11L60G1H16_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 1) (s := 17) M11L60G1H17_half (rangeStep (f := (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true)) (n := 0) (s := 18) M11L60G1H18_half (rangeEnd (fun g9 => if 1 < g9 then check10ForLg1g9 11 60 1 g9 else true) 19))))))))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G10H1_half : (if 10 < 1 then check10ForLg1g9 11 60 10 1 else true) = true := by rfl
theorem M11L60G10H2_half : (if 10 < 2 then check10ForLg1g9 11 60 10 2 else true) = true := by rfl
theorem M11L60G10H3_half : (if 10 < 3 then check10ForLg1g9 11 60 10 3 else true) = true := by rfl
theorem M11L60G10H4_half : (if 10 < 4 then check10ForLg1g9 11 60 10 4 else true) = true := by rfl
theorem M11L60G10H5_half : (if 10 < 5 then check10ForLg1g9 11 60 10 5 else true) = true := by rfl
theorem M11L60G10H6_half : (if 10 < 6 then check10ForLg1g9 11 60 10 6 else true) = true := by rfl
theorem M11L60G10H7_half : (if 10 < 7 then check10ForLg1g9 11 60 10 7 else true) = true := by rfl
theorem M11L60G10H8_half : (if 10 < 8 then check10ForLg1g9 11 60 10 8 else true) = true := by rfl
theorem M11L60G10H9_half : (if 10 < 9 then check10ForLg1g9 11 60 10 9 else true) = true := by rfl
theorem M11L60G10_ok : allRange 1 9 (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true) = true := by
  change allRangeGo 9 1 (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 8) (s := 1) M11L60G10H1_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 7) (s := 2) M11L60G10H2_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 6) (s := 3) M11L60G10H3_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 5) (s := 4) M11L60G10H4_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 4) (s := 5) M11L60G10H5_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 3) (s := 6) M11L60G10H6_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 2) (s := 7) M11L60G10H7_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 1) (s := 8) M11L60G10H8_half (rangeStep (f := (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true)) (n := 0) (s := 9) M11L60G10H9_half (rangeEnd (fun g9 => if 10 < g9 then check10ForLg1g9 11 60 10 g9 else true) 10)))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G11H1_half : (if 11 < 1 then check10ForLg1g9 11 60 11 1 else true) = true := by rfl
theorem M11L60G11H2_half : (if 11 < 2 then check10ForLg1g9 11 60 11 2 else true) = true := by rfl
theorem M11L60G11H3_half : (if 11 < 3 then check10ForLg1g9 11 60 11 3 else true) = true := by rfl
theorem M11L60G11H4_half : (if 11 < 4 then check10ForLg1g9 11 60 11 4 else true) = true := by rfl
theorem M11L60G11H5_half : (if 11 < 5 then check10ForLg1g9 11 60 11 5 else true) = true := by rfl
theorem M11L60G11H6_half : (if 11 < 6 then check10ForLg1g9 11 60 11 6 else true) = true := by rfl
theorem M11L60G11H7_half : (if 11 < 7 then check10ForLg1g9 11 60 11 7 else true) = true := by rfl
theorem M11L60G11H8_half : (if 11 < 8 then check10ForLg1g9 11 60 11 8 else true) = true := by rfl
theorem M11L60G11_ok : allRange 1 8 (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true) = true := by
  change allRangeGo 8 1 (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 7) (s := 1) M11L60G11H1_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 6) (s := 2) M11L60G11H2_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 5) (s := 3) M11L60G11H3_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 4) (s := 4) M11L60G11H4_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 3) (s := 5) M11L60G11H5_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 2) (s := 6) M11L60G11H6_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 1) (s := 7) M11L60G11H7_half (rangeStep (f := (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true)) (n := 0) (s := 8) M11L60G11H8_half (rangeEnd (fun g9 => if 11 < g9 then check10ForLg1g9 11 60 11 g9 else true) 9))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G12H1_half : (if 12 < 1 then check10ForLg1g9 11 60 12 1 else true) = true := by rfl
theorem M11L60G12H2_half : (if 12 < 2 then check10ForLg1g9 11 60 12 2 else true) = true := by rfl
theorem M11L60G12H3_half : (if 12 < 3 then check10ForLg1g9 11 60 12 3 else true) = true := by rfl
theorem M11L60G12H4_half : (if 12 < 4 then check10ForLg1g9 11 60 12 4 else true) = true := by rfl
theorem M11L60G12H5_half : (if 12 < 5 then check10ForLg1g9 11 60 12 5 else true) = true := by rfl
theorem M11L60G12H6_half : (if 12 < 6 then check10ForLg1g9 11 60 12 6 else true) = true := by rfl
theorem M11L60G12H7_half : (if 12 < 7 then check10ForLg1g9 11 60 12 7 else true) = true := by rfl
theorem M11L60G12_ok : allRange 1 7 (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true) = true := by
  change allRangeGo 7 1 (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 6) (s := 1) M11L60G12H1_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 5) (s := 2) M11L60G12H2_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 4) (s := 3) M11L60G12H3_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 3) (s := 4) M11L60G12H4_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 2) (s := 5) M11L60G12H5_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 1) (s := 6) M11L60G12H6_half (rangeStep (f := (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true)) (n := 0) (s := 7) M11L60G12H7_half (rangeEnd (fun g9 => if 12 < g9 then check10ForLg1g9 11 60 12 g9 else true) 8)))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G13H1_half : (if 13 < 1 then check10ForLg1g9 11 60 13 1 else true) = true := by rfl
theorem M11L60G13H2_half : (if 13 < 2 then check10ForLg1g9 11 60 13 2 else true) = true := by rfl
theorem M11L60G13H3_half : (if 13 < 3 then check10ForLg1g9 11 60 13 3 else true) = true := by rfl
theorem M11L60G13H4_half : (if 13 < 4 then check10ForLg1g9 11 60 13 4 else true) = true := by rfl
theorem M11L60G13H5_half : (if 13 < 5 then check10ForLg1g9 11 60 13 5 else true) = true := by rfl
theorem M11L60G13H6_half : (if 13 < 6 then check10ForLg1g9 11 60 13 6 else true) = true := by rfl
theorem M11L60G13_ok : allRange 1 6 (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true) = true := by
  change allRangeGo 6 1 (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 5) (s := 1) M11L60G13H1_half (rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 4) (s := 2) M11L60G13H2_half (rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 3) (s := 3) M11L60G13H3_half (rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 2) (s := 4) M11L60G13H4_half (rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 1) (s := 5) M11L60G13H5_half (rangeStep (f := (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true)) (n := 0) (s := 6) M11L60G13H6_half (rangeEnd (fun g9 => if 13 < g9 then check10ForLg1g9 11 60 13 g9 else true) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G14H1_half : (if 14 < 1 then check10ForLg1g9 11 60 14 1 else true) = true := by rfl
theorem M11L60G14H2_half : (if 14 < 2 then check10ForLg1g9 11 60 14 2 else true) = true := by rfl
theorem M11L60G14H3_half : (if 14 < 3 then check10ForLg1g9 11 60 14 3 else true) = true := by rfl
theorem M11L60G14H4_half : (if 14 < 4 then check10ForLg1g9 11 60 14 4 else true) = true := by rfl
theorem M11L60G14H5_half : (if 14 < 5 then check10ForLg1g9 11 60 14 5 else true) = true := by rfl
theorem M11L60G14_ok : allRange 1 5 (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true) = true := by
  change allRangeGo 5 1 (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true)) (n := 4) (s := 1) M11L60G14H1_half (rangeStep (f := (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true)) (n := 3) (s := 2) M11L60G14H2_half (rangeStep (f := (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true)) (n := 2) (s := 3) M11L60G14H3_half (rangeStep (f := (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true)) (n := 1) (s := 4) M11L60G14H4_half (rangeStep (f := (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true)) (n := 0) (s := 5) M11L60G14H5_half (rangeEnd (fun g9 => if 14 < g9 then check10ForLg1g9 11 60 14 g9 else true) 6)))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G15H1_half : (if 15 < 1 then check10ForLg1g9 11 60 15 1 else true) = true := by rfl
theorem M11L60G15H2_half : (if 15 < 2 then check10ForLg1g9 11 60 15 2 else true) = true := by rfl
theorem M11L60G15H3_half : (if 15 < 3 then check10ForLg1g9 11 60 15 3 else true) = true := by rfl
theorem M11L60G15H4_half : (if 15 < 4 then check10ForLg1g9 11 60 15 4 else true) = true := by rfl
theorem M11L60G15_ok : allRange 1 4 (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true) = true := by
  change allRangeGo 4 1 (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true)) (n := 3) (s := 1) M11L60G15H1_half (rangeStep (f := (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true)) (n := 2) (s := 2) M11L60G15H2_half (rangeStep (f := (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true)) (n := 1) (s := 3) M11L60G15H3_half (rangeStep (f := (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true)) (n := 0) (s := 4) M11L60G15H4_half (rangeEnd (fun g9 => if 15 < g9 then check10ForLg1g9 11 60 15 g9 else true) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G16H1_half : (if 16 < 1 then check10ForLg1g9 11 60 16 1 else true) = true := by rfl
theorem M11L60G16H2_half : (if 16 < 2 then check10ForLg1g9 11 60 16 2 else true) = true := by rfl
theorem M11L60G16H3_half : (if 16 < 3 then check10ForLg1g9 11 60 16 3 else true) = true := by rfl
theorem M11L60G16_ok : allRange 1 3 (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true) = true := by
  change allRangeGo 3 1 (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true)) (n := 2) (s := 1) M11L60G16H1_half (rangeStep (f := (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true)) (n := 1) (s := 2) M11L60G16H2_half (rangeStep (f := (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true)) (n := 0) (s := 3) M11L60G16H3_half (rangeEnd (fun g9 => if 16 < g9 then check10ForLg1g9 11 60 16 g9 else true) 4)))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G17H1_half : (if 17 < 1 then check10ForLg1g9 11 60 17 1 else true) = true := by rfl
theorem M11L60G17H2_half : (if 17 < 2 then check10ForLg1g9 11 60 17 2 else true) = true := by rfl
theorem M11L60G17_ok : allRange 1 2 (fun g9 => if 17 < g9 then check10ForLg1g9 11 60 17 g9 else true) = true := by
  change allRangeGo 2 1 (fun g9 => if 17 < g9 then check10ForLg1g9 11 60 17 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 17 < g9 then check10ForLg1g9 11 60 17 g9 else true)) (n := 1) (s := 1) M11L60G17H1_half (rangeStep (f := (fun g9 => if 17 < g9 then check10ForLg1g9 11 60 17 g9 else true)) (n := 0) (s := 2) M11L60G17H2_half (rangeEnd (fun g9 => if 17 < g9 then check10ForLg1g9 11 60 17 g9 else true) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G18H1_half : (if 18 < 1 then check10ForLg1g9 11 60 18 1 else true) = true := by rfl
theorem M11L60G18_ok : allRange 1 1 (fun g9 => if 18 < g9 then check10ForLg1g9 11 60 18 g9 else true) = true := by
  change allRangeGo 1 1 (fun g9 => if 18 < g9 then check10ForLg1g9 11 60 18 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 18 < g9 then check10ForLg1g9 11 60 18 g9 else true)) (n := 0) (s := 1) M11L60G18H1_half (rangeEnd (fun g9 => if 18 < g9 then check10ForLg1g9 11 60 18 g9 else true) 2)
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G2H1_half : (if 2 < 1 then check10ForLg1g9 11 60 2 1 else true) = true := by rfl
theorem M11L60G2H2_half : (if 2 < 2 then check10ForLg1g9 11 60 2 2 else true) = true := by rfl
theorem M11L60G2H3 : check10ForLg1g9 11 60 2 3 = true := by decide +kernel
theorem M11L60G2H3_half : (if 2 < 3 then check10ForLg1g9 11 60 2 3 else true) = true := by exact M11L60G2H3
theorem M11L60G2H4 : check10ForLg1g9 11 60 2 4 = true := by decide +kernel
theorem M11L60G2H4_half : (if 2 < 4 then check10ForLg1g9 11 60 2 4 else true) = true := by exact M11L60G2H4
theorem M11L60G2H5 : check10ForLg1g9 11 60 2 5 = true := by decide +kernel
theorem M11L60G2H5_half : (if 2 < 5 then check10ForLg1g9 11 60 2 5 else true) = true := by exact M11L60G2H5
theorem M11L60G2H6 : check10ForLg1g9 11 60 2 6 = true := by decide +kernel
theorem M11L60G2H6_half : (if 2 < 6 then check10ForLg1g9 11 60 2 6 else true) = true := by exact M11L60G2H6
theorem M11L60G2H7 : check10ForLg1g9 11 60 2 7 = true := by decide +kernel
theorem M11L60G2H7_half : (if 2 < 7 then check10ForLg1g9 11 60 2 7 else true) = true := by exact M11L60G2H7
theorem M11L60G2H8 : check10ForLg1g9 11 60 2 8 = true := by decide +kernel
theorem M11L60G2H8_half : (if 2 < 8 then check10ForLg1g9 11 60 2 8 else true) = true := by exact M11L60G2H8
theorem M11L60G2H9 : check10ForLg1g9 11 60 2 9 = true := by decide +kernel
theorem M11L60G2H9_half : (if 2 < 9 then check10ForLg1g9 11 60 2 9 else true) = true := by exact M11L60G2H9
theorem M11L60G2H10 : check10ForLg1g9 11 60 2 10 = true := by decide +kernel
theorem M11L60G2H10_half : (if 2 < 10 then check10ForLg1g9 11 60 2 10 else true) = true := by exact M11L60G2H10
theorem M11L60G2H11 : check10ForLg1g9 11 60 2 11 = true := by decide +kernel
theorem M11L60G2H11_half : (if 2 < 11 then check10ForLg1g9 11 60 2 11 else true) = true := by exact M11L60G2H11
theorem M11L60G2H12 : check10ForLg1g9 11 60 2 12 = true := by decide +kernel
theorem M11L60G2H12_half : (if 2 < 12 then check10ForLg1g9 11 60 2 12 else true) = true := by exact M11L60G2H12
theorem M11L60G2H13 : check10ForLg1g9 11 60 2 13 = true := by decide +kernel
theorem M11L60G2H13_half : (if 2 < 13 then check10ForLg1g9 11 60 2 13 else true) = true := by exact M11L60G2H13
theorem M11L60G2H14 : check10ForLg1g9 11 60 2 14 = true := by decide +kernel
theorem M11L60G2H14_half : (if 2 < 14 then check10ForLg1g9 11 60 2 14 else true) = true := by exact M11L60G2H14
theorem M11L60G2H15 : check10ForLg1g9 11 60 2 15 = true := by decide +kernel
theorem M11L60G2H15_half : (if 2 < 15 then check10ForLg1g9 11 60 2 15 else true) = true := by exact M11L60G2H15
theorem M11L60G2H16 : check10ForLg1g9 11 60 2 16 = true := by decide +kernel
theorem M11L60G2H16_half : (if 2 < 16 then check10ForLg1g9 11 60 2 16 else true) = true := by exact M11L60G2H16
theorem M11L60G2H17 : check10ForLg1g9 11 60 2 17 = true := by decide +kernel
theorem M11L60G2H17_half : (if 2 < 17 then check10ForLg1g9 11 60 2 17 else true) = true := by exact M11L60G2H17
theorem M11L60G2_ok : allRange 1 17 (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true) = true := by
  change allRangeGo 17 1 (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 16) (s := 1) M11L60G2H1_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 15) (s := 2) M11L60G2H2_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 14) (s := 3) M11L60G2H3_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 13) (s := 4) M11L60G2H4_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 12) (s := 5) M11L60G2H5_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 11) (s := 6) M11L60G2H6_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 10) (s := 7) M11L60G2H7_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 9) (s := 8) M11L60G2H8_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 8) (s := 9) M11L60G2H9_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 7) (s := 10) M11L60G2H10_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 6) (s := 11) M11L60G2H11_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 5) (s := 12) M11L60G2H12_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 4) (s := 13) M11L60G2H13_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 3) (s := 14) M11L60G2H14_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 2) (s := 15) M11L60G2H15_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 1) (s := 16) M11L60G2H16_half (rangeStep (f := (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true)) (n := 0) (s := 17) M11L60G2H17_half (rangeEnd (fun g9 => if 2 < g9 then check10ForLg1g9 11 60 2 g9 else true) 18)))))))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G3H1_half : (if 3 < 1 then check10ForLg1g9 11 60 3 1 else true) = true := by rfl
theorem M11L60G3H2_half : (if 3 < 2 then check10ForLg1g9 11 60 3 2 else true) = true := by rfl
theorem M11L60G3H3_half : (if 3 < 3 then check10ForLg1g9 11 60 3 3 else true) = true := by rfl
private theorem M11L60G3H4J1 : (check10ForLg1g9g2 11 60 3 4) 1 = true := by decide +kernel
private theorem M11L60G3H4J2 : (check10ForLg1g9g2 11 60 3 4) 2 = true := by decide +kernel
private theorem M11L60G3H4J3 : (check10ForLg1g9g2 11 60 3 4) 3 = true := by decide +kernel
private theorem M11L60G3H4J4 : (check10ForLg1g9g2 11 60 3 4) 4 = true := by decide +kernel
private theorem M11L60G3H4J5 : (check10ForLg1g9g2 11 60 3 4) 5 = true := by decide +kernel
private theorem M11L60G3H4J6 : (check10ForLg1g9g2 11 60 3 4) 6 = true := by decide +kernel
private theorem M11L60G3H4J7 : (check10ForLg1g9g2 11 60 3 4) 7 = true := by decide +kernel
private theorem M11L60G3H4J8 : (check10ForLg1g9g2 11 60 3 4) 8 = true := by decide +kernel
private theorem M11L60G3H4J9 : (check10ForLg1g9g2 11 60 3 4) 9 = true := by decide +kernel
private theorem M11L60G3H4J10 : (check10ForLg1g9g2 11 60 3 4) 10 = true := by decide +kernel
private theorem M11L60G3H4J11 : (check10ForLg1g9g2 11 60 3 4) 11 = true := by decide +kernel
private theorem M11L60G3H4J12 : (check10ForLg1g9g2 11 60 3 4) 12 = true := by decide +kernel
private theorem M11L60G3H4J13 : (check10ForLg1g9g2 11 60 3 4) 13 = true := by decide +kernel
private theorem M11L60G3H4J14 : (check10ForLg1g9g2 11 60 3 4) 14 = true := by decide +kernel
private theorem M11L60G3H4J15 : (check10ForLg1g9g2 11 60 3 4) 15 = true := by decide +kernel
private theorem M11L60G3H4J16 : (check10ForLg1g9g2 11 60 3 4) 16 = true := by decide +kernel
private theorem M11L60G3H4J17 : (check10ForLg1g9g2 11 60 3 4) 17 = true := by decide +kernel
private theorem M11L60G3H4J18 : (check10ForLg1g9g2 11 60 3 4) 18 = true := by decide +kernel
private theorem M11L60G3H4J19 : (check10ForLg1g9g2 11 60 3 4) 19 = true := by decide +kernel
private theorem M11L60G3H4J20 : (check10ForLg1g9g2 11 60 3 4) 20 = true := by decide +kernel
private theorem M11L60G3H4J21 : (check10ForLg1g9g2 11 60 3 4) 21 = true := by decide +kernel
private theorem M11L60G3H4J22 : (check10ForLg1g9g2 11 60 3 4) 22 = true := by decide +kernel
private theorem M11L60G3H4J23 : (check10ForLg1g9g2 11 60 3 4) 23 = true := by decide +kernel
private theorem M11L60G3H4J24 : (check10ForLg1g9g2 11 60 3 4) 24 = true := by decide +kernel
private theorem M11L60G3H4J25 : (check10ForLg1g9g2 11 60 3 4) 25 = true := by decide +kernel
private theorem M11L60G3H4J26 : (check10ForLg1g9g2 11 60 3 4) 26 = true := by decide +kernel
private theorem M11L60G3H4J27 : (check10ForLg1g9g2 11 60 3 4) 27 = true := by decide +kernel
private theorem M11L60G3H4J28 : (check10ForLg1g9g2 11 60 3 4) 28 = true := by decide +kernel
private theorem M11L60G3H4J29 : (check10ForLg1g9g2 11 60 3 4) 29 = true := by decide +kernel
private theorem M11L60G3H4J30 : (check10ForLg1g9g2 11 60 3 4) 30 = true := by decide +kernel
private theorem M11L60G3H4J31 : (check10ForLg1g9g2 11 60 3 4) 31 = true := by decide +kernel
private theorem M11L60G3H4J32 : (check10ForLg1g9g2 11 60 3 4) 32 = true := by decide +kernel
private theorem M11L60G3H4J33 : (check10ForLg1g9g2 11 60 3 4) 33 = true := by decide +kernel
private theorem M11L60G3H4J34 : (check10ForLg1g9g2 11 60 3 4) 34 = true := by decide +kernel
private theorem M11L60G3H4J35 : (check10ForLg1g9g2 11 60 3 4) 35 = true := by decide +kernel
private theorem M11L60G3H4J36 : (check10ForLg1g9g2 11 60 3 4) 36 = true := by decide +kernel
private theorem M11L60G3H4J37 : (check10ForLg1g9g2 11 60 3 4) 37 = true := by decide +kernel
private theorem M11L60G3H4J38 : (check10ForLg1g9g2 11 60 3 4) 38 = true := by decide +kernel
theorem M11L60G3H4 : check10ForLg1g9 11 60 3 4 = true := by
  change allRangeGo 38 1 (check10ForLg1g9g2 11 60 3 4) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 37) (s := 1) M11L60G3H4J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 36) (s := 2) M11L60G3H4J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 35) (s := 3) M11L60G3H4J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 34) (s := 4) M11L60G3H4J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 33) (s := 5) M11L60G3H4J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 32) (s := 6) M11L60G3H4J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 31) (s := 7) M11L60G3H4J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 30) (s := 8) M11L60G3H4J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 29) (s := 9) M11L60G3H4J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 28) (s := 10) M11L60G3H4J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 27) (s := 11) M11L60G3H4J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 26) (s := 12) M11L60G3H4J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 25) (s := 13) M11L60G3H4J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 24) (s := 14) M11L60G3H4J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 23) (s := 15) M11L60G3H4J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 22) (s := 16) M11L60G3H4J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 21) (s := 17) M11L60G3H4J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 20) (s := 18) M11L60G3H4J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 19) (s := 19) M11L60G3H4J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 18) (s := 20) M11L60G3H4J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 17) (s := 21) M11L60G3H4J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 16) (s := 22) M11L60G3H4J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 15) (s := 23) M11L60G3H4J23 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 14) (s := 24) M11L60G3H4J24 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 13) (s := 25) M11L60G3H4J25 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 12) (s := 26) M11L60G3H4J26 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 11) (s := 27) M11L60G3H4J27 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 10) (s := 28) M11L60G3H4J28 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 9) (s := 29) M11L60G3H4J29 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 8) (s := 30) M11L60G3H4J30 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 7) (s := 31) M11L60G3H4J31 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 6) (s := 32) M11L60G3H4J32 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 5) (s := 33) M11L60G3H4J33 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 4) (s := 34) M11L60G3H4J34 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 3) (s := 35) M11L60G3H4J35 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 2) (s := 36) M11L60G3H4J36 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 1) (s := 37) M11L60G3H4J37 (rangeStep (f := (check10ForLg1g9g2 11 60 3 4)) (n := 0) (s := 38) M11L60G3H4J38 (rangeEnd (check10ForLg1g9g2 11 60 3 4) 39))))))))))))))))))))))))))))))))))))))
theorem M11L60G3H4_half : (if 3 < 4 then check10ForLg1g9 11 60 3 4 else true) = true := by exact M11L60G3H4
private theorem M11L60G3H5J1 : (check10ForLg1g9g2 11 60 3 5) 1 = true := by decide +kernel
private theorem M11L60G3H5J2 : (check10ForLg1g9g2 11 60 3 5) 2 = true := by decide +kernel
private theorem M11L60G3H5J3 : (check10ForLg1g9g2 11 60 3 5) 3 = true := by decide +kernel
private theorem M11L60G3H5J4 : (check10ForLg1g9g2 11 60 3 5) 4 = true := by decide +kernel
private theorem M11L60G3H5J5 : (check10ForLg1g9g2 11 60 3 5) 5 = true := by decide +kernel
private theorem M11L60G3H5J6 : (check10ForLg1g9g2 11 60 3 5) 6 = true := by decide +kernel
private theorem M11L60G3H5J7 : (check10ForLg1g9g2 11 60 3 5) 7 = true := by decide +kernel
private theorem M11L60G3H5J8 : (check10ForLg1g9g2 11 60 3 5) 8 = true := by decide +kernel
private theorem M11L60G3H5J9 : (check10ForLg1g9g2 11 60 3 5) 9 = true := by decide +kernel
private theorem M11L60G3H5J10 : (check10ForLg1g9g2 11 60 3 5) 10 = true := by decide +kernel
private theorem M11L60G3H5J11 : (check10ForLg1g9g2 11 60 3 5) 11 = true := by decide +kernel
private theorem M11L60G3H5J12 : (check10ForLg1g9g2 11 60 3 5) 12 = true := by decide +kernel
private theorem M11L60G3H5J13 : (check10ForLg1g9g2 11 60 3 5) 13 = true := by decide +kernel
private theorem M11L60G3H5J14 : (check10ForLg1g9g2 11 60 3 5) 14 = true := by decide +kernel
private theorem M11L60G3H5J15 : (check10ForLg1g9g2 11 60 3 5) 15 = true := by decide +kernel
private theorem M11L60G3H5J16 : (check10ForLg1g9g2 11 60 3 5) 16 = true := by decide +kernel
private theorem M11L60G3H5J17 : (check10ForLg1g9g2 11 60 3 5) 17 = true := by decide +kernel
private theorem M11L60G3H5J18 : (check10ForLg1g9g2 11 60 3 5) 18 = true := by decide +kernel
private theorem M11L60G3H5J19 : (check10ForLg1g9g2 11 60 3 5) 19 = true := by decide +kernel
private theorem M11L60G3H5J20 : (check10ForLg1g9g2 11 60 3 5) 20 = true := by decide +kernel
private theorem M11L60G3H5J21 : (check10ForLg1g9g2 11 60 3 5) 21 = true := by decide +kernel
private theorem M11L60G3H5J22 : (check10ForLg1g9g2 11 60 3 5) 22 = true := by decide +kernel
private theorem M11L60G3H5J23 : (check10ForLg1g9g2 11 60 3 5) 23 = true := by decide +kernel
private theorem M11L60G3H5J24 : (check10ForLg1g9g2 11 60 3 5) 24 = true := by decide +kernel
private theorem M11L60G3H5J25 : (check10ForLg1g9g2 11 60 3 5) 25 = true := by decide +kernel
private theorem M11L60G3H5J26 : (check10ForLg1g9g2 11 60 3 5) 26 = true := by decide +kernel
private theorem M11L60G3H5J27 : (check10ForLg1g9g2 11 60 3 5) 27 = true := by decide +kernel
private theorem M11L60G3H5J28 : (check10ForLg1g9g2 11 60 3 5) 28 = true := by decide +kernel
private theorem M11L60G3H5J29 : (check10ForLg1g9g2 11 60 3 5) 29 = true := by decide +kernel
private theorem M11L60G3H5J30 : (check10ForLg1g9g2 11 60 3 5) 30 = true := by decide +kernel
private theorem M11L60G3H5J31 : (check10ForLg1g9g2 11 60 3 5) 31 = true := by decide +kernel
private theorem M11L60G3H5J32 : (check10ForLg1g9g2 11 60 3 5) 32 = true := by decide +kernel
private theorem M11L60G3H5J33 : (check10ForLg1g9g2 11 60 3 5) 33 = true := by decide +kernel
private theorem M11L60G3H5J34 : (check10ForLg1g9g2 11 60 3 5) 34 = true := by decide +kernel
private theorem M11L60G3H5J35 : (check10ForLg1g9g2 11 60 3 5) 35 = true := by decide +kernel
theorem M11L60G3H5 : check10ForLg1g9 11 60 3 5 = true := by
  change allRangeGo 35 1 (check10ForLg1g9g2 11 60 3 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 34) (s := 1) M11L60G3H5J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 33) (s := 2) M11L60G3H5J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 32) (s := 3) M11L60G3H5J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 31) (s := 4) M11L60G3H5J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 30) (s := 5) M11L60G3H5J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 29) (s := 6) M11L60G3H5J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 28) (s := 7) M11L60G3H5J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 27) (s := 8) M11L60G3H5J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 26) (s := 9) M11L60G3H5J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 25) (s := 10) M11L60G3H5J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 24) (s := 11) M11L60G3H5J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 23) (s := 12) M11L60G3H5J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 22) (s := 13) M11L60G3H5J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 21) (s := 14) M11L60G3H5J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 20) (s := 15) M11L60G3H5J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 19) (s := 16) M11L60G3H5J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 18) (s := 17) M11L60G3H5J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 17) (s := 18) M11L60G3H5J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 16) (s := 19) M11L60G3H5J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 15) (s := 20) M11L60G3H5J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 14) (s := 21) M11L60G3H5J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 13) (s := 22) M11L60G3H5J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 12) (s := 23) M11L60G3H5J23 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 11) (s := 24) M11L60G3H5J24 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 10) (s := 25) M11L60G3H5J25 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 9) (s := 26) M11L60G3H5J26 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 8) (s := 27) M11L60G3H5J27 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 7) (s := 28) M11L60G3H5J28 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 6) (s := 29) M11L60G3H5J29 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 5) (s := 30) M11L60G3H5J30 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 4) (s := 31) M11L60G3H5J31 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 3) (s := 32) M11L60G3H5J32 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 2) (s := 33) M11L60G3H5J33 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 1) (s := 34) M11L60G3H5J34 (rangeStep (f := (check10ForLg1g9g2 11 60 3 5)) (n := 0) (s := 35) M11L60G3H5J35 (rangeEnd (check10ForLg1g9g2 11 60 3 5) 36)))))))))))))))))))))))))))))))))))
theorem M11L60G3H5_half : (if 3 < 5 then check10ForLg1g9 11 60 3 5 else true) = true := by exact M11L60G3H5
private theorem M11L60G3H6J1 : (check10ForLg1g9g2 11 60 3 6) 1 = true := by decide +kernel
private theorem M11L60G3H6J2 : (check10ForLg1g9g2 11 60 3 6) 2 = true := by decide +kernel
private theorem M11L60G3H6J3 : (check10ForLg1g9g2 11 60 3 6) 3 = true := by decide +kernel
private theorem M11L60G3H6J4 : (check10ForLg1g9g2 11 60 3 6) 4 = true := by decide +kernel
private theorem M11L60G3H6J5 : (check10ForLg1g9g2 11 60 3 6) 5 = true := by decide +kernel
private theorem M11L60G3H6J6 : (check10ForLg1g9g2 11 60 3 6) 6 = true := by decide +kernel
private theorem M11L60G3H6J7 : (check10ForLg1g9g2 11 60 3 6) 7 = true := by decide +kernel
private theorem M11L60G3H6J8 : (check10ForLg1g9g2 11 60 3 6) 8 = true := by decide +kernel
private theorem M11L60G3H6J9 : (check10ForLg1g9g2 11 60 3 6) 9 = true := by decide +kernel
private theorem M11L60G3H6J10 : (check10ForLg1g9g2 11 60 3 6) 10 = true := by decide +kernel
private theorem M11L60G3H6J11 : (check10ForLg1g9g2 11 60 3 6) 11 = true := by decide +kernel
private theorem M11L60G3H6J12 : (check10ForLg1g9g2 11 60 3 6) 12 = true := by decide +kernel
private theorem M11L60G3H6J13 : (check10ForLg1g9g2 11 60 3 6) 13 = true := by decide +kernel
private theorem M11L60G3H6J14 : (check10ForLg1g9g2 11 60 3 6) 14 = true := by decide +kernel
private theorem M11L60G3H6J15 : (check10ForLg1g9g2 11 60 3 6) 15 = true := by decide +kernel
private theorem M11L60G3H6J16 : (check10ForLg1g9g2 11 60 3 6) 16 = true := by decide +kernel
private theorem M11L60G3H6J17 : (check10ForLg1g9g2 11 60 3 6) 17 = true := by decide +kernel
private theorem M11L60G3H6J18 : (check10ForLg1g9g2 11 60 3 6) 18 = true := by decide +kernel
private theorem M11L60G3H6J19 : (check10ForLg1g9g2 11 60 3 6) 19 = true := by decide +kernel
private theorem M11L60G3H6J20 : (check10ForLg1g9g2 11 60 3 6) 20 = true := by decide +kernel
private theorem M11L60G3H6J21 : (check10ForLg1g9g2 11 60 3 6) 21 = true := by decide +kernel
private theorem M11L60G3H6J22 : (check10ForLg1g9g2 11 60 3 6) 22 = true := by decide +kernel
private theorem M11L60G3H6J23 : (check10ForLg1g9g2 11 60 3 6) 23 = true := by decide +kernel
private theorem M11L60G3H6J24 : (check10ForLg1g9g2 11 60 3 6) 24 = true := by decide +kernel
private theorem M11L60G3H6J25 : (check10ForLg1g9g2 11 60 3 6) 25 = true := by decide +kernel
private theorem M11L60G3H6J26 : (check10ForLg1g9g2 11 60 3 6) 26 = true := by decide +kernel
private theorem M11L60G3H6J27 : (check10ForLg1g9g2 11 60 3 6) 27 = true := by decide +kernel
private theorem M11L60G3H6J28 : (check10ForLg1g9g2 11 60 3 6) 28 = true := by decide +kernel
private theorem M11L60G3H6J29 : (check10ForLg1g9g2 11 60 3 6) 29 = true := by decide +kernel
private theorem M11L60G3H6J30 : (check10ForLg1g9g2 11 60 3 6) 30 = true := by decide +kernel
private theorem M11L60G3H6J31 : (check10ForLg1g9g2 11 60 3 6) 31 = true := by decide +kernel
private theorem M11L60G3H6J32 : (check10ForLg1g9g2 11 60 3 6) 32 = true := by decide +kernel
theorem M11L60G3H6 : check10ForLg1g9 11 60 3 6 = true := by
  change allRangeGo 32 1 (check10ForLg1g9g2 11 60 3 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 31) (s := 1) M11L60G3H6J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 30) (s := 2) M11L60G3H6J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 29) (s := 3) M11L60G3H6J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 28) (s := 4) M11L60G3H6J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 27) (s := 5) M11L60G3H6J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 26) (s := 6) M11L60G3H6J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 25) (s := 7) M11L60G3H6J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 24) (s := 8) M11L60G3H6J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 23) (s := 9) M11L60G3H6J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 22) (s := 10) M11L60G3H6J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 21) (s := 11) M11L60G3H6J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 20) (s := 12) M11L60G3H6J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 19) (s := 13) M11L60G3H6J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 18) (s := 14) M11L60G3H6J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 17) (s := 15) M11L60G3H6J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 16) (s := 16) M11L60G3H6J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 15) (s := 17) M11L60G3H6J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 14) (s := 18) M11L60G3H6J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 13) (s := 19) M11L60G3H6J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 12) (s := 20) M11L60G3H6J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 11) (s := 21) M11L60G3H6J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 10) (s := 22) M11L60G3H6J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 9) (s := 23) M11L60G3H6J23 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 8) (s := 24) M11L60G3H6J24 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 7) (s := 25) M11L60G3H6J25 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 6) (s := 26) M11L60G3H6J26 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 5) (s := 27) M11L60G3H6J27 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 4) (s := 28) M11L60G3H6J28 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 3) (s := 29) M11L60G3H6J29 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 2) (s := 30) M11L60G3H6J30 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 1) (s := 31) M11L60G3H6J31 (rangeStep (f := (check10ForLg1g9g2 11 60 3 6)) (n := 0) (s := 32) M11L60G3H6J32 (rangeEnd (check10ForLg1g9g2 11 60 3 6) 33))))))))))))))))))))))))))))))))
theorem M11L60G3H6_half : (if 3 < 6 then check10ForLg1g9 11 60 3 6 else true) = true := by exact M11L60G3H6
private theorem M11L60G3H7J1 : (check10ForLg1g9g2 11 60 3 7) 1 = true := by decide +kernel
private theorem M11L60G3H7J2 : (check10ForLg1g9g2 11 60 3 7) 2 = true := by decide +kernel
private theorem M11L60G3H7J3 : (check10ForLg1g9g2 11 60 3 7) 3 = true := by decide +kernel
private theorem M11L60G3H7J4 : (check10ForLg1g9g2 11 60 3 7) 4 = true := by decide +kernel
private theorem M11L60G3H7J5 : (check10ForLg1g9g2 11 60 3 7) 5 = true := by decide +kernel
private theorem M11L60G3H7J6 : (check10ForLg1g9g2 11 60 3 7) 6 = true := by decide +kernel
private theorem M11L60G3H7J7 : (check10ForLg1g9g2 11 60 3 7) 7 = true := by decide +kernel
private theorem M11L60G3H7J8 : (check10ForLg1g9g2 11 60 3 7) 8 = true := by decide +kernel
private theorem M11L60G3H7J9 : (check10ForLg1g9g2 11 60 3 7) 9 = true := by decide +kernel
private theorem M11L60G3H7J10 : (check10ForLg1g9g2 11 60 3 7) 10 = true := by decide +kernel
private theorem M11L60G3H7J11 : (check10ForLg1g9g2 11 60 3 7) 11 = true := by decide +kernel
private theorem M11L60G3H7J12 : (check10ForLg1g9g2 11 60 3 7) 12 = true := by decide +kernel
private theorem M11L60G3H7J13 : (check10ForLg1g9g2 11 60 3 7) 13 = true := by decide +kernel
private theorem M11L60G3H7J14 : (check10ForLg1g9g2 11 60 3 7) 14 = true := by decide +kernel
private theorem M11L60G3H7J15 : (check10ForLg1g9g2 11 60 3 7) 15 = true := by decide +kernel
private theorem M11L60G3H7J16 : (check10ForLg1g9g2 11 60 3 7) 16 = true := by decide +kernel
private theorem M11L60G3H7J17 : (check10ForLg1g9g2 11 60 3 7) 17 = true := by decide +kernel
private theorem M11L60G3H7J18 : (check10ForLg1g9g2 11 60 3 7) 18 = true := by decide +kernel
private theorem M11L60G3H7J19 : (check10ForLg1g9g2 11 60 3 7) 19 = true := by decide +kernel
private theorem M11L60G3H7J20 : (check10ForLg1g9g2 11 60 3 7) 20 = true := by decide +kernel
private theorem M11L60G3H7J21 : (check10ForLg1g9g2 11 60 3 7) 21 = true := by decide +kernel
private theorem M11L60G3H7J22 : (check10ForLg1g9g2 11 60 3 7) 22 = true := by decide +kernel
private theorem M11L60G3H7J23 : (check10ForLg1g9g2 11 60 3 7) 23 = true := by decide +kernel
private theorem M11L60G3H7J24 : (check10ForLg1g9g2 11 60 3 7) 24 = true := by decide +kernel
private theorem M11L60G3H7J25 : (check10ForLg1g9g2 11 60 3 7) 25 = true := by decide +kernel
private theorem M11L60G3H7J26 : (check10ForLg1g9g2 11 60 3 7) 26 = true := by decide +kernel
private theorem M11L60G3H7J27 : (check10ForLg1g9g2 11 60 3 7) 27 = true := by decide +kernel
private theorem M11L60G3H7J28 : (check10ForLg1g9g2 11 60 3 7) 28 = true := by decide +kernel
private theorem M11L60G3H7J29 : (check10ForLg1g9g2 11 60 3 7) 29 = true := by decide +kernel
theorem M11L60G3H7 : check10ForLg1g9 11 60 3 7 = true := by
  change allRangeGo 29 1 (check10ForLg1g9g2 11 60 3 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 28) (s := 1) M11L60G3H7J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 27) (s := 2) M11L60G3H7J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 26) (s := 3) M11L60G3H7J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 25) (s := 4) M11L60G3H7J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 24) (s := 5) M11L60G3H7J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 23) (s := 6) M11L60G3H7J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 22) (s := 7) M11L60G3H7J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 21) (s := 8) M11L60G3H7J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 20) (s := 9) M11L60G3H7J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 19) (s := 10) M11L60G3H7J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 18) (s := 11) M11L60G3H7J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 17) (s := 12) M11L60G3H7J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 16) (s := 13) M11L60G3H7J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 15) (s := 14) M11L60G3H7J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 14) (s := 15) M11L60G3H7J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 13) (s := 16) M11L60G3H7J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 12) (s := 17) M11L60G3H7J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 11) (s := 18) M11L60G3H7J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 10) (s := 19) M11L60G3H7J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 9) (s := 20) M11L60G3H7J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 8) (s := 21) M11L60G3H7J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 7) (s := 22) M11L60G3H7J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 6) (s := 23) M11L60G3H7J23 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 5) (s := 24) M11L60G3H7J24 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 4) (s := 25) M11L60G3H7J25 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 3) (s := 26) M11L60G3H7J26 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 2) (s := 27) M11L60G3H7J27 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 1) (s := 28) M11L60G3H7J28 (rangeStep (f := (check10ForLg1g9g2 11 60 3 7)) (n := 0) (s := 29) M11L60G3H7J29 (rangeEnd (check10ForLg1g9g2 11 60 3 7) 30)))))))))))))))))))))))))))))
theorem M11L60G3H7_half : (if 3 < 7 then check10ForLg1g9 11 60 3 7 else true) = true := by exact M11L60G3H7
private theorem M11L60G3H8J1 : (check10ForLg1g9g2 11 60 3 8) 1 = true := by decide +kernel
private theorem M11L60G3H8J2 : (check10ForLg1g9g2 11 60 3 8) 2 = true := by decide +kernel
private theorem M11L60G3H8J3 : (check10ForLg1g9g2 11 60 3 8) 3 = true := by decide +kernel
private theorem M11L60G3H8J4 : (check10ForLg1g9g2 11 60 3 8) 4 = true := by decide +kernel
private theorem M11L60G3H8J5 : (check10ForLg1g9g2 11 60 3 8) 5 = true := by decide +kernel
private theorem M11L60G3H8J6 : (check10ForLg1g9g2 11 60 3 8) 6 = true := by decide +kernel
private theorem M11L60G3H8J7 : (check10ForLg1g9g2 11 60 3 8) 7 = true := by decide +kernel
private theorem M11L60G3H8J8 : (check10ForLg1g9g2 11 60 3 8) 8 = true := by decide +kernel
private theorem M11L60G3H8J9 : (check10ForLg1g9g2 11 60 3 8) 9 = true := by decide +kernel
private theorem M11L60G3H8J10 : (check10ForLg1g9g2 11 60 3 8) 10 = true := by decide +kernel
private theorem M11L60G3H8J11 : (check10ForLg1g9g2 11 60 3 8) 11 = true := by decide +kernel
private theorem M11L60G3H8J12 : (check10ForLg1g9g2 11 60 3 8) 12 = true := by decide +kernel
private theorem M11L60G3H8J13 : (check10ForLg1g9g2 11 60 3 8) 13 = true := by decide +kernel
private theorem M11L60G3H8J14 : (check10ForLg1g9g2 11 60 3 8) 14 = true := by decide +kernel
private theorem M11L60G3H8J15 : (check10ForLg1g9g2 11 60 3 8) 15 = true := by decide +kernel
private theorem M11L60G3H8J16 : (check10ForLg1g9g2 11 60 3 8) 16 = true := by decide +kernel
private theorem M11L60G3H8J17 : (check10ForLg1g9g2 11 60 3 8) 17 = true := by decide +kernel
private theorem M11L60G3H8J18 : (check10ForLg1g9g2 11 60 3 8) 18 = true := by decide +kernel
private theorem M11L60G3H8J19 : (check10ForLg1g9g2 11 60 3 8) 19 = true := by decide +kernel
private theorem M11L60G3H8J20 : (check10ForLg1g9g2 11 60 3 8) 20 = true := by decide +kernel
private theorem M11L60G3H8J21 : (check10ForLg1g9g2 11 60 3 8) 21 = true := by decide +kernel
private theorem M11L60G3H8J22 : (check10ForLg1g9g2 11 60 3 8) 22 = true := by decide +kernel
private theorem M11L60G3H8J23 : (check10ForLg1g9g2 11 60 3 8) 23 = true := by decide +kernel
private theorem M11L60G3H8J24 : (check10ForLg1g9g2 11 60 3 8) 24 = true := by decide +kernel
private theorem M11L60G3H8J25 : (check10ForLg1g9g2 11 60 3 8) 25 = true := by decide +kernel
private theorem M11L60G3H8J26 : (check10ForLg1g9g2 11 60 3 8) 26 = true := by decide +kernel
theorem M11L60G3H8 : check10ForLg1g9 11 60 3 8 = true := by
  change allRangeGo 26 1 (check10ForLg1g9g2 11 60 3 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 25) (s := 1) M11L60G3H8J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 24) (s := 2) M11L60G3H8J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 23) (s := 3) M11L60G3H8J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 22) (s := 4) M11L60G3H8J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 21) (s := 5) M11L60G3H8J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 20) (s := 6) M11L60G3H8J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 19) (s := 7) M11L60G3H8J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 18) (s := 8) M11L60G3H8J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 17) (s := 9) M11L60G3H8J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 16) (s := 10) M11L60G3H8J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 15) (s := 11) M11L60G3H8J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 14) (s := 12) M11L60G3H8J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 13) (s := 13) M11L60G3H8J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 12) (s := 14) M11L60G3H8J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 11) (s := 15) M11L60G3H8J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 10) (s := 16) M11L60G3H8J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 9) (s := 17) M11L60G3H8J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 8) (s := 18) M11L60G3H8J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 7) (s := 19) M11L60G3H8J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 6) (s := 20) M11L60G3H8J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 5) (s := 21) M11L60G3H8J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 4) (s := 22) M11L60G3H8J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 3) (s := 23) M11L60G3H8J23 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 2) (s := 24) M11L60G3H8J24 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 1) (s := 25) M11L60G3H8J25 (rangeStep (f := (check10ForLg1g9g2 11 60 3 8)) (n := 0) (s := 26) M11L60G3H8J26 (rangeEnd (check10ForLg1g9g2 11 60 3 8) 27))))))))))))))))))))))))))
theorem M11L60G3H8_half : (if 3 < 8 then check10ForLg1g9 11 60 3 8 else true) = true := by exact M11L60G3H8
private theorem M11L60G3H9J1 : (check10ForLg1g9g2 11 60 3 9) 1 = true := by decide +kernel
private theorem M11L60G3H9J2 : (check10ForLg1g9g2 11 60 3 9) 2 = true := by decide +kernel
private theorem M11L60G3H9J3 : (check10ForLg1g9g2 11 60 3 9) 3 = true := by decide +kernel
private theorem M11L60G3H9J4 : (check10ForLg1g9g2 11 60 3 9) 4 = true := by decide +kernel
private theorem M11L60G3H9J5 : (check10ForLg1g9g2 11 60 3 9) 5 = true := by decide +kernel
private theorem M11L60G3H9J6 : (check10ForLg1g9g2 11 60 3 9) 6 = true := by decide +kernel
private theorem M11L60G3H9J7 : (check10ForLg1g9g2 11 60 3 9) 7 = true := by decide +kernel
private theorem M11L60G3H9J8 : (check10ForLg1g9g2 11 60 3 9) 8 = true := by decide +kernel
private theorem M11L60G3H9J9 : (check10ForLg1g9g2 11 60 3 9) 9 = true := by decide +kernel
private theorem M11L60G3H9J10 : (check10ForLg1g9g2 11 60 3 9) 10 = true := by decide +kernel
private theorem M11L60G3H9J11 : (check10ForLg1g9g2 11 60 3 9) 11 = true := by decide +kernel
private theorem M11L60G3H9J12 : (check10ForLg1g9g2 11 60 3 9) 12 = true := by decide +kernel
private theorem M11L60G3H9J13 : (check10ForLg1g9g2 11 60 3 9) 13 = true := by decide +kernel
private theorem M11L60G3H9J14 : (check10ForLg1g9g2 11 60 3 9) 14 = true := by decide +kernel
private theorem M11L60G3H9J15 : (check10ForLg1g9g2 11 60 3 9) 15 = true := by decide +kernel
private theorem M11L60G3H9J16 : (check10ForLg1g9g2 11 60 3 9) 16 = true := by decide +kernel
private theorem M11L60G3H9J17 : (check10ForLg1g9g2 11 60 3 9) 17 = true := by decide +kernel
private theorem M11L60G3H9J18 : (check10ForLg1g9g2 11 60 3 9) 18 = true := by decide +kernel
private theorem M11L60G3H9J19 : (check10ForLg1g9g2 11 60 3 9) 19 = true := by decide +kernel
private theorem M11L60G3H9J20 : (check10ForLg1g9g2 11 60 3 9) 20 = true := by decide +kernel
private theorem M11L60G3H9J21 : (check10ForLg1g9g2 11 60 3 9) 21 = true := by decide +kernel
private theorem M11L60G3H9J22 : (check10ForLg1g9g2 11 60 3 9) 22 = true := by decide +kernel
private theorem M11L60G3H9J23 : (check10ForLg1g9g2 11 60 3 9) 23 = true := by decide +kernel
theorem M11L60G3H9 : check10ForLg1g9 11 60 3 9 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 60 3 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 22) (s := 1) M11L60G3H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 21) (s := 2) M11L60G3H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 20) (s := 3) M11L60G3H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 19) (s := 4) M11L60G3H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 18) (s := 5) M11L60G3H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 17) (s := 6) M11L60G3H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 16) (s := 7) M11L60G3H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 15) (s := 8) M11L60G3H9J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 14) (s := 9) M11L60G3H9J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 13) (s := 10) M11L60G3H9J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 12) (s := 11) M11L60G3H9J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 11) (s := 12) M11L60G3H9J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 10) (s := 13) M11L60G3H9J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 9) (s := 14) M11L60G3H9J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 8) (s := 15) M11L60G3H9J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 7) (s := 16) M11L60G3H9J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 6) (s := 17) M11L60G3H9J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 5) (s := 18) M11L60G3H9J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 4) (s := 19) M11L60G3H9J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 3) (s := 20) M11L60G3H9J20 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 2) (s := 21) M11L60G3H9J21 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 1) (s := 22) M11L60G3H9J22 (rangeStep (f := (check10ForLg1g9g2 11 60 3 9)) (n := 0) (s := 23) M11L60G3H9J23 (rangeEnd (check10ForLg1g9g2 11 60 3 9) 24)))))))))))))))))))))))
theorem M11L60G3H9_half : (if 3 < 9 then check10ForLg1g9 11 60 3 9 else true) = true := by exact M11L60G3H9
private theorem M11L60G3H10J1 : (check10ForLg1g9g2 11 60 3 10) 1 = true := by decide +kernel
private theorem M11L60G3H10J2 : (check10ForLg1g9g2 11 60 3 10) 2 = true := by decide +kernel
private theorem M11L60G3H10J3 : (check10ForLg1g9g2 11 60 3 10) 3 = true := by decide +kernel
private theorem M11L60G3H10J4 : (check10ForLg1g9g2 11 60 3 10) 4 = true := by decide +kernel
private theorem M11L60G3H10J5 : (check10ForLg1g9g2 11 60 3 10) 5 = true := by decide +kernel
private theorem M11L60G3H10J6 : (check10ForLg1g9g2 11 60 3 10) 6 = true := by decide +kernel
private theorem M11L60G3H10J7 : (check10ForLg1g9g2 11 60 3 10) 7 = true := by decide +kernel
private theorem M11L60G3H10J8 : (check10ForLg1g9g2 11 60 3 10) 8 = true := by decide +kernel
private theorem M11L60G3H10J9 : (check10ForLg1g9g2 11 60 3 10) 9 = true := by decide +kernel
private theorem M11L60G3H10J10 : (check10ForLg1g9g2 11 60 3 10) 10 = true := by decide +kernel
private theorem M11L60G3H10J11 : (check10ForLg1g9g2 11 60 3 10) 11 = true := by decide +kernel
private theorem M11L60G3H10J12 : (check10ForLg1g9g2 11 60 3 10) 12 = true := by decide +kernel
private theorem M11L60G3H10J13 : (check10ForLg1g9g2 11 60 3 10) 13 = true := by decide +kernel
private theorem M11L60G3H10J14 : (check10ForLg1g9g2 11 60 3 10) 14 = true := by decide +kernel
private theorem M11L60G3H10J15 : (check10ForLg1g9g2 11 60 3 10) 15 = true := by decide +kernel
private theorem M11L60G3H10J16 : (check10ForLg1g9g2 11 60 3 10) 16 = true := by decide +kernel
private theorem M11L60G3H10J17 : (check10ForLg1g9g2 11 60 3 10) 17 = true := by decide +kernel
private theorem M11L60G3H10J18 : (check10ForLg1g9g2 11 60 3 10) 18 = true := by decide +kernel
private theorem M11L60G3H10J19 : (check10ForLg1g9g2 11 60 3 10) 19 = true := by decide +kernel
private theorem M11L60G3H10J20 : (check10ForLg1g9g2 11 60 3 10) 20 = true := by decide +kernel
theorem M11L60G3H10 : check10ForLg1g9 11 60 3 10 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 60 3 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 19) (s := 1) M11L60G3H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 18) (s := 2) M11L60G3H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 17) (s := 3) M11L60G3H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 16) (s := 4) M11L60G3H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 15) (s := 5) M11L60G3H10J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 14) (s := 6) M11L60G3H10J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 13) (s := 7) M11L60G3H10J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 12) (s := 8) M11L60G3H10J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 11) (s := 9) M11L60G3H10J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 10) (s := 10) M11L60G3H10J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 9) (s := 11) M11L60G3H10J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 8) (s := 12) M11L60G3H10J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 7) (s := 13) M11L60G3H10J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 6) (s := 14) M11L60G3H10J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 5) (s := 15) M11L60G3H10J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 4) (s := 16) M11L60G3H10J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 3) (s := 17) M11L60G3H10J17 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 2) (s := 18) M11L60G3H10J18 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 1) (s := 19) M11L60G3H10J19 (rangeStep (f := (check10ForLg1g9g2 11 60 3 10)) (n := 0) (s := 20) M11L60G3H10J20 (rangeEnd (check10ForLg1g9g2 11 60 3 10) 21))))))))))))))))))))
theorem M11L60G3H10_half : (if 3 < 10 then check10ForLg1g9 11 60 3 10 else true) = true := by exact M11L60G3H10
private theorem M11L60G3H11J1 : (check10ForLg1g9g2 11 60 3 11) 1 = true := by decide +kernel
private theorem M11L60G3H11J2 : (check10ForLg1g9g2 11 60 3 11) 2 = true := by decide +kernel
private theorem M11L60G3H11J3 : (check10ForLg1g9g2 11 60 3 11) 3 = true := by decide +kernel
private theorem M11L60G3H11J4 : (check10ForLg1g9g2 11 60 3 11) 4 = true := by decide +kernel
private theorem M11L60G3H11J5 : (check10ForLg1g9g2 11 60 3 11) 5 = true := by decide +kernel
private theorem M11L60G3H11J6 : (check10ForLg1g9g2 11 60 3 11) 6 = true := by decide +kernel
private theorem M11L60G3H11J7 : (check10ForLg1g9g2 11 60 3 11) 7 = true := by decide +kernel
private theorem M11L60G3H11J8 : (check10ForLg1g9g2 11 60 3 11) 8 = true := by decide +kernel
private theorem M11L60G3H11J9 : (check10ForLg1g9g2 11 60 3 11) 9 = true := by decide +kernel
private theorem M11L60G3H11J10 : (check10ForLg1g9g2 11 60 3 11) 10 = true := by decide +kernel
private theorem M11L60G3H11J11 : (check10ForLg1g9g2 11 60 3 11) 11 = true := by decide +kernel
private theorem M11L60G3H11J12 : (check10ForLg1g9g2 11 60 3 11) 12 = true := by decide +kernel
private theorem M11L60G3H11J13 : (check10ForLg1g9g2 11 60 3 11) 13 = true := by decide +kernel
private theorem M11L60G3H11J14 : (check10ForLg1g9g2 11 60 3 11) 14 = true := by decide +kernel
private theorem M11L60G3H11J15 : (check10ForLg1g9g2 11 60 3 11) 15 = true := by decide +kernel
private theorem M11L60G3H11J16 : (check10ForLg1g9g2 11 60 3 11) 16 = true := by decide +kernel
private theorem M11L60G3H11J17 : (check10ForLg1g9g2 11 60 3 11) 17 = true := by decide +kernel
theorem M11L60G3H11 : check10ForLg1g9 11 60 3 11 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 60 3 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 16) (s := 1) M11L60G3H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 15) (s := 2) M11L60G3H11J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 14) (s := 3) M11L60G3H11J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 13) (s := 4) M11L60G3H11J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 12) (s := 5) M11L60G3H11J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 11) (s := 6) M11L60G3H11J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 10) (s := 7) M11L60G3H11J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 9) (s := 8) M11L60G3H11J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 8) (s := 9) M11L60G3H11J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 7) (s := 10) M11L60G3H11J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 6) (s := 11) M11L60G3H11J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 5) (s := 12) M11L60G3H11J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 4) (s := 13) M11L60G3H11J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 3) (s := 14) M11L60G3H11J14 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 2) (s := 15) M11L60G3H11J15 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 1) (s := 16) M11L60G3H11J16 (rangeStep (f := (check10ForLg1g9g2 11 60 3 11)) (n := 0) (s := 17) M11L60G3H11J17 (rangeEnd (check10ForLg1g9g2 11 60 3 11) 18)))))))))))))))))
theorem M11L60G3H11_half : (if 3 < 11 then check10ForLg1g9 11 60 3 11 else true) = true := by exact M11L60G3H11
private theorem M11L60G3H12J1 : (check10ForLg1g9g2 11 60 3 12) 1 = true := by decide +kernel
private theorem M11L60G3H12J2 : (check10ForLg1g9g2 11 60 3 12) 2 = true := by decide +kernel
private theorem M11L60G3H12J3 : (check10ForLg1g9g2 11 60 3 12) 3 = true := by decide +kernel
private theorem M11L60G3H12J4 : (check10ForLg1g9g2 11 60 3 12) 4 = true := by decide +kernel
private theorem M11L60G3H12J5 : (check10ForLg1g9g2 11 60 3 12) 5 = true := by decide +kernel
private theorem M11L60G3H12J6 : (check10ForLg1g9g2 11 60 3 12) 6 = true := by decide +kernel
private theorem M11L60G3H12J7 : (check10ForLg1g9g2 11 60 3 12) 7 = true := by decide +kernel
private theorem M11L60G3H12J8 : (check10ForLg1g9g2 11 60 3 12) 8 = true := by decide +kernel
private theorem M11L60G3H12J9 : (check10ForLg1g9g2 11 60 3 12) 9 = true := by decide +kernel
private theorem M11L60G3H12J10 : (check10ForLg1g9g2 11 60 3 12) 10 = true := by decide +kernel
private theorem M11L60G3H12J11 : (check10ForLg1g9g2 11 60 3 12) 11 = true := by decide +kernel
private theorem M11L60G3H12J12 : (check10ForLg1g9g2 11 60 3 12) 12 = true := by decide +kernel
private theorem M11L60G3H12J13 : (check10ForLg1g9g2 11 60 3 12) 13 = true := by decide +kernel
private theorem M11L60G3H12J14 : (check10ForLg1g9g2 11 60 3 12) 14 = true := by decide +kernel
theorem M11L60G3H12 : check10ForLg1g9 11 60 3 12 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 60 3 12) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 13) (s := 1) M11L60G3H12J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 12) (s := 2) M11L60G3H12J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 11) (s := 3) M11L60G3H12J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 10) (s := 4) M11L60G3H12J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 9) (s := 5) M11L60G3H12J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 8) (s := 6) M11L60G3H12J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 7) (s := 7) M11L60G3H12J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 6) (s := 8) M11L60G3H12J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 5) (s := 9) M11L60G3H12J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 4) (s := 10) M11L60G3H12J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 3) (s := 11) M11L60G3H12J11 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 2) (s := 12) M11L60G3H12J12 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 1) (s := 13) M11L60G3H12J13 (rangeStep (f := (check10ForLg1g9g2 11 60 3 12)) (n := 0) (s := 14) M11L60G3H12J14 (rangeEnd (check10ForLg1g9g2 11 60 3 12) 15))))))))))))))
theorem M11L60G3H12_half : (if 3 < 12 then check10ForLg1g9 11 60 3 12 else true) = true := by exact M11L60G3H12
private theorem M11L60G3H13J1 : (check10ForLg1g9g2 11 60 3 13) 1 = true := by decide +kernel
private theorem M11L60G3H13J2 : (check10ForLg1g9g2 11 60 3 13) 2 = true := by decide +kernel
private theorem M11L60G3H13J3 : (check10ForLg1g9g2 11 60 3 13) 3 = true := by decide +kernel
private theorem M11L60G3H13J4 : (check10ForLg1g9g2 11 60 3 13) 4 = true := by decide +kernel
private theorem M11L60G3H13J5 : (check10ForLg1g9g2 11 60 3 13) 5 = true := by decide +kernel
private theorem M11L60G3H13J6 : (check10ForLg1g9g2 11 60 3 13) 6 = true := by decide +kernel
private theorem M11L60G3H13J7 : (check10ForLg1g9g2 11 60 3 13) 7 = true := by decide +kernel
private theorem M11L60G3H13J8 : (check10ForLg1g9g2 11 60 3 13) 8 = true := by decide +kernel
private theorem M11L60G3H13J9 : (check10ForLg1g9g2 11 60 3 13) 9 = true := by decide +kernel
private theorem M11L60G3H13J10 : (check10ForLg1g9g2 11 60 3 13) 10 = true := by decide +kernel
private theorem M11L60G3H13J11 : (check10ForLg1g9g2 11 60 3 13) 11 = true := by decide +kernel
theorem M11L60G3H13 : check10ForLg1g9 11 60 3 13 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 60 3 13) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 10) (s := 1) M11L60G3H13J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 9) (s := 2) M11L60G3H13J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 8) (s := 3) M11L60G3H13J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 7) (s := 4) M11L60G3H13J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 6) (s := 5) M11L60G3H13J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 5) (s := 6) M11L60G3H13J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 4) (s := 7) M11L60G3H13J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 3) (s := 8) M11L60G3H13J8 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 2) (s := 9) M11L60G3H13J9 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 1) (s := 10) M11L60G3H13J10 (rangeStep (f := (check10ForLg1g9g2 11 60 3 13)) (n := 0) (s := 11) M11L60G3H13J11 (rangeEnd (check10ForLg1g9g2 11 60 3 13) 12)))))))))))
theorem M11L60G3H13_half : (if 3 < 13 then check10ForLg1g9 11 60 3 13 else true) = true := by exact M11L60G3H13
private theorem M11L60G3H14J1 : (check10ForLg1g9g2 11 60 3 14) 1 = true := by decide +kernel
private theorem M11L60G3H14J2 : (check10ForLg1g9g2 11 60 3 14) 2 = true := by decide +kernel
private theorem M11L60G3H14J3 : (check10ForLg1g9g2 11 60 3 14) 3 = true := by decide +kernel
private theorem M11L60G3H14J4 : (check10ForLg1g9g2 11 60 3 14) 4 = true := by decide +kernel
private theorem M11L60G3H14J5 : (check10ForLg1g9g2 11 60 3 14) 5 = true := by decide +kernel
private theorem M11L60G3H14J6 : (check10ForLg1g9g2 11 60 3 14) 6 = true := by decide +kernel
private theorem M11L60G3H14J7 : (check10ForLg1g9g2 11 60 3 14) 7 = true := by decide +kernel
private theorem M11L60G3H14J8 : (check10ForLg1g9g2 11 60 3 14) 8 = true := by decide +kernel
theorem M11L60G3H14 : check10ForLg1g9 11 60 3 14 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 3 14) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 7) (s := 1) M11L60G3H14J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 6) (s := 2) M11L60G3H14J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 5) (s := 3) M11L60G3H14J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 4) (s := 4) M11L60G3H14J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 3) (s := 5) M11L60G3H14J5 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 2) (s := 6) M11L60G3H14J6 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 1) (s := 7) M11L60G3H14J7 (rangeStep (f := (check10ForLg1g9g2 11 60 3 14)) (n := 0) (s := 8) M11L60G3H14J8 (rangeEnd (check10ForLg1g9g2 11 60 3 14) 9))))))))
theorem M11L60G3H14_half : (if 3 < 14 then check10ForLg1g9 11 60 3 14 else true) = true := by exact M11L60G3H14
private theorem M11L60G3H15J1 : (check10ForLg1g9g2 11 60 3 15) 1 = true := by decide +kernel
private theorem M11L60G3H15J2 : (check10ForLg1g9g2 11 60 3 15) 2 = true := by decide +kernel
private theorem M11L60G3H15J3 : (check10ForLg1g9g2 11 60 3 15) 3 = true := by decide +kernel
private theorem M11L60G3H15J4 : (check10ForLg1g9g2 11 60 3 15) 4 = true := by decide +kernel
private theorem M11L60G3H15J5 : (check10ForLg1g9g2 11 60 3 15) 5 = true := by decide +kernel
theorem M11L60G3H15 : check10ForLg1g9 11 60 3 15 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 3 15) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 15)) (n := 4) (s := 1) M11L60G3H15J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 15)) (n := 3) (s := 2) M11L60G3H15J2 (rangeStep (f := (check10ForLg1g9g2 11 60 3 15)) (n := 2) (s := 3) M11L60G3H15J3 (rangeStep (f := (check10ForLg1g9g2 11 60 3 15)) (n := 1) (s := 4) M11L60G3H15J4 (rangeStep (f := (check10ForLg1g9g2 11 60 3 15)) (n := 0) (s := 5) M11L60G3H15J5 (rangeEnd (check10ForLg1g9g2 11 60 3 15) 6)))))
theorem M11L60G3H15_half : (if 3 < 15 then check10ForLg1g9 11 60 3 15 else true) = true := by exact M11L60G3H15
private theorem M11L60G3H16J1 : (check10ForLg1g9g2 11 60 3 16) 1 = true := by decide +kernel
private theorem M11L60G3H16J2 : (check10ForLg1g9g2 11 60 3 16) 2 = true := by decide +kernel
theorem M11L60G3H16 : check10ForLg1g9 11 60 3 16 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 3 16) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 3 16)) (n := 1) (s := 1) M11L60G3H16J1 (rangeStep (f := (check10ForLg1g9g2 11 60 3 16)) (n := 0) (s := 2) M11L60G3H16J2 (rangeEnd (check10ForLg1g9g2 11 60 3 16) 3))
theorem M11L60G3H16_half : (if 3 < 16 then check10ForLg1g9 11 60 3 16 else true) = true := by exact M11L60G3H16
theorem M11L60G3_ok : allRange 1 16 (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true) = true := by
  change allRangeGo 16 1 (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 15) (s := 1) M11L60G3H1_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 14) (s := 2) M11L60G3H2_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 13) (s := 3) M11L60G3H3_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 12) (s := 4) M11L60G3H4_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 11) (s := 5) M11L60G3H5_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 10) (s := 6) M11L60G3H6_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 9) (s := 7) M11L60G3H7_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 8) (s := 8) M11L60G3H8_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 7) (s := 9) M11L60G3H9_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 6) (s := 10) M11L60G3H10_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 5) (s := 11) M11L60G3H11_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 4) (s := 12) M11L60G3H12_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 3) (s := 13) M11L60G3H13_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 2) (s := 14) M11L60G3H14_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 1) (s := 15) M11L60G3H15_half (rangeStep (f := (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true)) (n := 0) (s := 16) M11L60G3H16_half (rangeEnd (fun g9 => if 3 < g9 then check10ForLg1g9 11 60 3 g9 else true) 17))))))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G4H1_half : (if 4 < 1 then check10ForLg1g9 11 60 4 1 else true) = true := by rfl
theorem M11L60G4H2_half : (if 4 < 2 then check10ForLg1g9 11 60 4 2 else true) = true := by rfl
theorem M11L60G4H3_half : (if 4 < 3 then check10ForLg1g9 11 60 4 3 else true) = true := by rfl
theorem M11L60G4H4_half : (if 4 < 4 then check10ForLg1g9 11 60 4 4 else true) = true := by rfl
private theorem M11L60G4H5J1 : (check10ForLg1g9g2 11 60 4 5) 1 = true := by decide +kernel
private theorem M11L60G4H5J2 : (check10ForLg1g9g2 11 60 4 5) 2 = true := by decide +kernel
private theorem M11L60G4H5J3 : (check10ForLg1g9g2 11 60 4 5) 3 = true := by decide +kernel
private theorem M11L60G4H5J4 : (check10ForLg1g9g2 11 60 4 5) 4 = true := by decide +kernel
private theorem M11L60G4H5J5 : (check10ForLg1g9g2 11 60 4 5) 5 = true := by decide +kernel
private theorem M11L60G4H5J6 : (check10ForLg1g9g2 11 60 4 5) 6 = true := by decide +kernel
private theorem M11L60G4H5J7 : (check10ForLg1g9g2 11 60 4 5) 7 = true := by decide +kernel
private theorem M11L60G4H5J8 : (check10ForLg1g9g2 11 60 4 5) 8 = true := by decide +kernel
private theorem M11L60G4H5J9 : (check10ForLg1g9g2 11 60 4 5) 9 = true := by decide +kernel
private theorem M11L60G4H5J10 : (check10ForLg1g9g2 11 60 4 5) 10 = true := by decide +kernel
private theorem M11L60G4H5J11 : (check10ForLg1g9g2 11 60 4 5) 11 = true := by decide +kernel
private theorem M11L60G4H5J12 : (check10ForLg1g9g2 11 60 4 5) 12 = true := by decide +kernel
private theorem M11L60G4H5J13 : (check10ForLg1g9g2 11 60 4 5) 13 = true := by decide +kernel
private theorem M11L60G4H5J14 : (check10ForLg1g9g2 11 60 4 5) 14 = true := by decide +kernel
private theorem M11L60G4H5J15 : (check10ForLg1g9g2 11 60 4 5) 15 = true := by decide +kernel
private theorem M11L60G4H5J16 : (check10ForLg1g9g2 11 60 4 5) 16 = true := by decide +kernel
private theorem M11L60G4H5J17 : (check10ForLg1g9g2 11 60 4 5) 17 = true := by decide +kernel
private theorem M11L60G4H5J18 : (check10ForLg1g9g2 11 60 4 5) 18 = true := by decide +kernel
private theorem M11L60G4H5J19 : (check10ForLg1g9g2 11 60 4 5) 19 = true := by decide +kernel
private theorem M11L60G4H5J20 : (check10ForLg1g9g2 11 60 4 5) 20 = true := by decide +kernel
private theorem M11L60G4H5J21 : (check10ForLg1g9g2 11 60 4 5) 21 = true := by decide +kernel
private theorem M11L60G4H5J22 : (check10ForLg1g9g2 11 60 4 5) 22 = true := by decide +kernel
private theorem M11L60G4H5J23 : (check10ForLg1g9g2 11 60 4 5) 23 = true := by decide +kernel
private theorem M11L60G4H5J24 : (check10ForLg1g9g2 11 60 4 5) 24 = true := by decide +kernel
private theorem M11L60G4H5J25 : (check10ForLg1g9g2 11 60 4 5) 25 = true := by decide +kernel
private theorem M11L60G4H5J26 : (check10ForLg1g9g2 11 60 4 5) 26 = true := by decide +kernel
private theorem M11L60G4H5J27 : (check10ForLg1g9g2 11 60 4 5) 27 = true := by decide +kernel
private theorem M11L60G4H5J28 : (check10ForLg1g9g2 11 60 4 5) 28 = true := by decide +kernel
private theorem M11L60G4H5J29 : (check10ForLg1g9g2 11 60 4 5) 29 = true := by decide +kernel
private theorem M11L60G4H5J30 : (check10ForLg1g9g2 11 60 4 5) 30 = true := by decide +kernel
private theorem M11L60G4H5J31 : (check10ForLg1g9g2 11 60 4 5) 31 = true := by decide +kernel
private theorem M11L60G4H5J32 : (check10ForLg1g9g2 11 60 4 5) 32 = true := by decide +kernel
theorem M11L60G4H5 : check10ForLg1g9 11 60 4 5 = true := by
  change allRangeGo 32 1 (check10ForLg1g9g2 11 60 4 5) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 31) (s := 1) M11L60G4H5J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 30) (s := 2) M11L60G4H5J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 29) (s := 3) M11L60G4H5J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 28) (s := 4) M11L60G4H5J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 27) (s := 5) M11L60G4H5J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 26) (s := 6) M11L60G4H5J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 25) (s := 7) M11L60G4H5J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 24) (s := 8) M11L60G4H5J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 23) (s := 9) M11L60G4H5J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 22) (s := 10) M11L60G4H5J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 21) (s := 11) M11L60G4H5J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 20) (s := 12) M11L60G4H5J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 19) (s := 13) M11L60G4H5J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 18) (s := 14) M11L60G4H5J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 17) (s := 15) M11L60G4H5J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 16) (s := 16) M11L60G4H5J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 15) (s := 17) M11L60G4H5J17 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 14) (s := 18) M11L60G4H5J18 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 13) (s := 19) M11L60G4H5J19 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 12) (s := 20) M11L60G4H5J20 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 11) (s := 21) M11L60G4H5J21 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 10) (s := 22) M11L60G4H5J22 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 9) (s := 23) M11L60G4H5J23 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 8) (s := 24) M11L60G4H5J24 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 7) (s := 25) M11L60G4H5J25 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 6) (s := 26) M11L60G4H5J26 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 5) (s := 27) M11L60G4H5J27 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 4) (s := 28) M11L60G4H5J28 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 3) (s := 29) M11L60G4H5J29 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 2) (s := 30) M11L60G4H5J30 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 1) (s := 31) M11L60G4H5J31 (rangeStep (f := (check10ForLg1g9g2 11 60 4 5)) (n := 0) (s := 32) M11L60G4H5J32 (rangeEnd (check10ForLg1g9g2 11 60 4 5) 33))))))))))))))))))))))))))))))))
theorem M11L60G4H5_half : (if 4 < 5 then check10ForLg1g9 11 60 4 5 else true) = true := by exact M11L60G4H5
private theorem M11L60G4H6J1 : (check10ForLg1g9g2 11 60 4 6) 1 = true := by decide +kernel
private theorem M11L60G4H6J2 : (check10ForLg1g9g2 11 60 4 6) 2 = true := by decide +kernel
private theorem M11L60G4H6J3 : (check10ForLg1g9g2 11 60 4 6) 3 = true := by decide +kernel
private theorem M11L60G4H6J4 : (check10ForLg1g9g2 11 60 4 6) 4 = true := by decide +kernel
private theorem M11L60G4H6J5 : (check10ForLg1g9g2 11 60 4 6) 5 = true := by decide +kernel
private theorem M11L60G4H6J6 : (check10ForLg1g9g2 11 60 4 6) 6 = true := by decide +kernel
private theorem M11L60G4H6J7 : (check10ForLg1g9g2 11 60 4 6) 7 = true := by decide +kernel
private theorem M11L60G4H6J8 : (check10ForLg1g9g2 11 60 4 6) 8 = true := by decide +kernel
private theorem M11L60G4H6J9 : (check10ForLg1g9g2 11 60 4 6) 9 = true := by decide +kernel
private theorem M11L60G4H6J10 : (check10ForLg1g9g2 11 60 4 6) 10 = true := by decide +kernel
private theorem M11L60G4H6J11 : (check10ForLg1g9g2 11 60 4 6) 11 = true := by decide +kernel
private theorem M11L60G4H6J12 : (check10ForLg1g9g2 11 60 4 6) 12 = true := by decide +kernel
private theorem M11L60G4H6J13 : (check10ForLg1g9g2 11 60 4 6) 13 = true := by decide +kernel
private theorem M11L60G4H6J14 : (check10ForLg1g9g2 11 60 4 6) 14 = true := by decide +kernel
private theorem M11L60G4H6J15 : (check10ForLg1g9g2 11 60 4 6) 15 = true := by decide +kernel
private theorem M11L60G4H6J16 : (check10ForLg1g9g2 11 60 4 6) 16 = true := by decide +kernel
private theorem M11L60G4H6J17 : (check10ForLg1g9g2 11 60 4 6) 17 = true := by decide +kernel
private theorem M11L60G4H6J18 : (check10ForLg1g9g2 11 60 4 6) 18 = true := by decide +kernel
private theorem M11L60G4H6J19 : (check10ForLg1g9g2 11 60 4 6) 19 = true := by decide +kernel
private theorem M11L60G4H6J20 : (check10ForLg1g9g2 11 60 4 6) 20 = true := by decide +kernel
private theorem M11L60G4H6J21 : (check10ForLg1g9g2 11 60 4 6) 21 = true := by decide +kernel
private theorem M11L60G4H6J22 : (check10ForLg1g9g2 11 60 4 6) 22 = true := by decide +kernel
private theorem M11L60G4H6J23 : (check10ForLg1g9g2 11 60 4 6) 23 = true := by decide +kernel
private theorem M11L60G4H6J24 : (check10ForLg1g9g2 11 60 4 6) 24 = true := by decide +kernel
private theorem M11L60G4H6J25 : (check10ForLg1g9g2 11 60 4 6) 25 = true := by decide +kernel
private theorem M11L60G4H6J26 : (check10ForLg1g9g2 11 60 4 6) 26 = true := by decide +kernel
private theorem M11L60G4H6J27 : (check10ForLg1g9g2 11 60 4 6) 27 = true := by decide +kernel
private theorem M11L60G4H6J28 : (check10ForLg1g9g2 11 60 4 6) 28 = true := by decide +kernel
private theorem M11L60G4H6J29 : (check10ForLg1g9g2 11 60 4 6) 29 = true := by decide +kernel
theorem M11L60G4H6 : check10ForLg1g9 11 60 4 6 = true := by
  change allRangeGo 29 1 (check10ForLg1g9g2 11 60 4 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 28) (s := 1) M11L60G4H6J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 27) (s := 2) M11L60G4H6J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 26) (s := 3) M11L60G4H6J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 25) (s := 4) M11L60G4H6J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 24) (s := 5) M11L60G4H6J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 23) (s := 6) M11L60G4H6J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 22) (s := 7) M11L60G4H6J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 21) (s := 8) M11L60G4H6J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 20) (s := 9) M11L60G4H6J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 19) (s := 10) M11L60G4H6J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 18) (s := 11) M11L60G4H6J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 17) (s := 12) M11L60G4H6J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 16) (s := 13) M11L60G4H6J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 15) (s := 14) M11L60G4H6J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 14) (s := 15) M11L60G4H6J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 13) (s := 16) M11L60G4H6J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 12) (s := 17) M11L60G4H6J17 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 11) (s := 18) M11L60G4H6J18 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 10) (s := 19) M11L60G4H6J19 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 9) (s := 20) M11L60G4H6J20 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 8) (s := 21) M11L60G4H6J21 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 7) (s := 22) M11L60G4H6J22 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 6) (s := 23) M11L60G4H6J23 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 5) (s := 24) M11L60G4H6J24 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 4) (s := 25) M11L60G4H6J25 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 3) (s := 26) M11L60G4H6J26 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 2) (s := 27) M11L60G4H6J27 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 1) (s := 28) M11L60G4H6J28 (rangeStep (f := (check10ForLg1g9g2 11 60 4 6)) (n := 0) (s := 29) M11L60G4H6J29 (rangeEnd (check10ForLg1g9g2 11 60 4 6) 30)))))))))))))))))))))))))))))
theorem M11L60G4H6_half : (if 4 < 6 then check10ForLg1g9 11 60 4 6 else true) = true := by exact M11L60G4H6
private theorem M11L60G4H7J1 : (check10ForLg1g9g2 11 60 4 7) 1 = true := by decide +kernel
private theorem M11L60G4H7J2 : (check10ForLg1g9g2 11 60 4 7) 2 = true := by decide +kernel
private theorem M11L60G4H7J3 : (check10ForLg1g9g2 11 60 4 7) 3 = true := by decide +kernel
private theorem M11L60G4H7J4 : (check10ForLg1g9g2 11 60 4 7) 4 = true := by decide +kernel
private theorem M11L60G4H7J5 : (check10ForLg1g9g2 11 60 4 7) 5 = true := by decide +kernel
private theorem M11L60G4H7J6 : (check10ForLg1g9g2 11 60 4 7) 6 = true := by decide +kernel
private theorem M11L60G4H7J7 : (check10ForLg1g9g2 11 60 4 7) 7 = true := by decide +kernel
private theorem M11L60G4H7J8 : (check10ForLg1g9g2 11 60 4 7) 8 = true := by decide +kernel
private theorem M11L60G4H7J9 : (check10ForLg1g9g2 11 60 4 7) 9 = true := by decide +kernel
private theorem M11L60G4H7J10 : (check10ForLg1g9g2 11 60 4 7) 10 = true := by decide +kernel
private theorem M11L60G4H7J11 : (check10ForLg1g9g2 11 60 4 7) 11 = true := by decide +kernel
private theorem M11L60G4H7J12 : (check10ForLg1g9g2 11 60 4 7) 12 = true := by decide +kernel
private theorem M11L60G4H7J13 : (check10ForLg1g9g2 11 60 4 7) 13 = true := by decide +kernel
private theorem M11L60G4H7J14 : (check10ForLg1g9g2 11 60 4 7) 14 = true := by decide +kernel
private theorem M11L60G4H7J15 : (check10ForLg1g9g2 11 60 4 7) 15 = true := by decide +kernel
private theorem M11L60G4H7J16 : (check10ForLg1g9g2 11 60 4 7) 16 = true := by decide +kernel
private theorem M11L60G4H7J17 : (check10ForLg1g9g2 11 60 4 7) 17 = true := by decide +kernel
private theorem M11L60G4H7J18 : (check10ForLg1g9g2 11 60 4 7) 18 = true := by decide +kernel
private theorem M11L60G4H7J19 : (check10ForLg1g9g2 11 60 4 7) 19 = true := by decide +kernel
private theorem M11L60G4H7J20 : (check10ForLg1g9g2 11 60 4 7) 20 = true := by decide +kernel
private theorem M11L60G4H7J21 : (check10ForLg1g9g2 11 60 4 7) 21 = true := by decide +kernel
private theorem M11L60G4H7J22 : (check10ForLg1g9g2 11 60 4 7) 22 = true := by decide +kernel
private theorem M11L60G4H7J23 : (check10ForLg1g9g2 11 60 4 7) 23 = true := by decide +kernel
private theorem M11L60G4H7J24 : (check10ForLg1g9g2 11 60 4 7) 24 = true := by decide +kernel
private theorem M11L60G4H7J25 : (check10ForLg1g9g2 11 60 4 7) 25 = true := by decide +kernel
private theorem M11L60G4H7J26 : (check10ForLg1g9g2 11 60 4 7) 26 = true := by decide +kernel
theorem M11L60G4H7 : check10ForLg1g9 11 60 4 7 = true := by
  change allRangeGo 26 1 (check10ForLg1g9g2 11 60 4 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 25) (s := 1) M11L60G4H7J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 24) (s := 2) M11L60G4H7J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 23) (s := 3) M11L60G4H7J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 22) (s := 4) M11L60G4H7J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 21) (s := 5) M11L60G4H7J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 20) (s := 6) M11L60G4H7J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 19) (s := 7) M11L60G4H7J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 18) (s := 8) M11L60G4H7J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 17) (s := 9) M11L60G4H7J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 16) (s := 10) M11L60G4H7J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 15) (s := 11) M11L60G4H7J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 14) (s := 12) M11L60G4H7J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 13) (s := 13) M11L60G4H7J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 12) (s := 14) M11L60G4H7J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 11) (s := 15) M11L60G4H7J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 10) (s := 16) M11L60G4H7J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 9) (s := 17) M11L60G4H7J17 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 8) (s := 18) M11L60G4H7J18 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 7) (s := 19) M11L60G4H7J19 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 6) (s := 20) M11L60G4H7J20 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 5) (s := 21) M11L60G4H7J21 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 4) (s := 22) M11L60G4H7J22 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 3) (s := 23) M11L60G4H7J23 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 2) (s := 24) M11L60G4H7J24 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 1) (s := 25) M11L60G4H7J25 (rangeStep (f := (check10ForLg1g9g2 11 60 4 7)) (n := 0) (s := 26) M11L60G4H7J26 (rangeEnd (check10ForLg1g9g2 11 60 4 7) 27))))))))))))))))))))))))))
theorem M11L60G4H7_half : (if 4 < 7 then check10ForLg1g9 11 60 4 7 else true) = true := by exact M11L60G4H7
private theorem M11L60G4H8J1 : (check10ForLg1g9g2 11 60 4 8) 1 = true := by decide +kernel
private theorem M11L60G4H8J2 : (check10ForLg1g9g2 11 60 4 8) 2 = true := by decide +kernel
private theorem M11L60G4H8J3 : (check10ForLg1g9g2 11 60 4 8) 3 = true := by decide +kernel
private theorem M11L60G4H8J4 : (check10ForLg1g9g2 11 60 4 8) 4 = true := by decide +kernel
private theorem M11L60G4H8J5 : (check10ForLg1g9g2 11 60 4 8) 5 = true := by decide +kernel
private theorem M11L60G4H8J6 : (check10ForLg1g9g2 11 60 4 8) 6 = true := by decide +kernel
private theorem M11L60G4H8J7 : (check10ForLg1g9g2 11 60 4 8) 7 = true := by decide +kernel
private theorem M11L60G4H8J8 : (check10ForLg1g9g2 11 60 4 8) 8 = true := by decide +kernel
private theorem M11L60G4H8J9 : (check10ForLg1g9g2 11 60 4 8) 9 = true := by decide +kernel
private theorem M11L60G4H8J10 : (check10ForLg1g9g2 11 60 4 8) 10 = true := by decide +kernel
private theorem M11L60G4H8J11 : (check10ForLg1g9g2 11 60 4 8) 11 = true := by decide +kernel
private theorem M11L60G4H8J12 : (check10ForLg1g9g2 11 60 4 8) 12 = true := by decide +kernel
private theorem M11L60G4H8J13 : (check10ForLg1g9g2 11 60 4 8) 13 = true := by decide +kernel
private theorem M11L60G4H8J14 : (check10ForLg1g9g2 11 60 4 8) 14 = true := by decide +kernel
private theorem M11L60G4H8J15 : (check10ForLg1g9g2 11 60 4 8) 15 = true := by decide +kernel
private theorem M11L60G4H8J16 : (check10ForLg1g9g2 11 60 4 8) 16 = true := by decide +kernel
private theorem M11L60G4H8J17 : (check10ForLg1g9g2 11 60 4 8) 17 = true := by decide +kernel
private theorem M11L60G4H8J18 : (check10ForLg1g9g2 11 60 4 8) 18 = true := by decide +kernel
private theorem M11L60G4H8J19 : (check10ForLg1g9g2 11 60 4 8) 19 = true := by decide +kernel
private theorem M11L60G4H8J20 : (check10ForLg1g9g2 11 60 4 8) 20 = true := by decide +kernel
private theorem M11L60G4H8J21 : (check10ForLg1g9g2 11 60 4 8) 21 = true := by decide +kernel
private theorem M11L60G4H8J22 : (check10ForLg1g9g2 11 60 4 8) 22 = true := by decide +kernel
private theorem M11L60G4H8J23 : (check10ForLg1g9g2 11 60 4 8) 23 = true := by decide +kernel
theorem M11L60G4H8 : check10ForLg1g9 11 60 4 8 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 60 4 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 22) (s := 1) M11L60G4H8J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 21) (s := 2) M11L60G4H8J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 20) (s := 3) M11L60G4H8J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 19) (s := 4) M11L60G4H8J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 18) (s := 5) M11L60G4H8J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 17) (s := 6) M11L60G4H8J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 16) (s := 7) M11L60G4H8J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 15) (s := 8) M11L60G4H8J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 14) (s := 9) M11L60G4H8J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 13) (s := 10) M11L60G4H8J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 12) (s := 11) M11L60G4H8J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 11) (s := 12) M11L60G4H8J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 10) (s := 13) M11L60G4H8J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 9) (s := 14) M11L60G4H8J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 8) (s := 15) M11L60G4H8J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 7) (s := 16) M11L60G4H8J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 6) (s := 17) M11L60G4H8J17 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 5) (s := 18) M11L60G4H8J18 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 4) (s := 19) M11L60G4H8J19 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 3) (s := 20) M11L60G4H8J20 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 2) (s := 21) M11L60G4H8J21 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 1) (s := 22) M11L60G4H8J22 (rangeStep (f := (check10ForLg1g9g2 11 60 4 8)) (n := 0) (s := 23) M11L60G4H8J23 (rangeEnd (check10ForLg1g9g2 11 60 4 8) 24)))))))))))))))))))))))
theorem M11L60G4H8_half : (if 4 < 8 then check10ForLg1g9 11 60 4 8 else true) = true := by exact M11L60G4H8
private theorem M11L60G4H9J1 : (check10ForLg1g9g2 11 60 4 9) 1 = true := by decide +kernel
private theorem M11L60G4H9J2 : (check10ForLg1g9g2 11 60 4 9) 2 = true := by decide +kernel
private theorem M11L60G4H9J3 : (check10ForLg1g9g2 11 60 4 9) 3 = true := by decide +kernel
private theorem M11L60G4H9J4 : (check10ForLg1g9g2 11 60 4 9) 4 = true := by decide +kernel
private theorem M11L60G4H9J5 : (check10ForLg1g9g2 11 60 4 9) 5 = true := by decide +kernel
private theorem M11L60G4H9J6 : (check10ForLg1g9g2 11 60 4 9) 6 = true := by decide +kernel
private theorem M11L60G4H9J7 : (check10ForLg1g9g2 11 60 4 9) 7 = true := by decide +kernel
private theorem M11L60G4H9J8 : (check10ForLg1g9g2 11 60 4 9) 8 = true := by decide +kernel
private theorem M11L60G4H9J9 : (check10ForLg1g9g2 11 60 4 9) 9 = true := by decide +kernel
private theorem M11L60G4H9J10 : (check10ForLg1g9g2 11 60 4 9) 10 = true := by decide +kernel
private theorem M11L60G4H9J11 : (check10ForLg1g9g2 11 60 4 9) 11 = true := by decide +kernel
private theorem M11L60G4H9J12 : (check10ForLg1g9g2 11 60 4 9) 12 = true := by decide +kernel
private theorem M11L60G4H9J13 : (check10ForLg1g9g2 11 60 4 9) 13 = true := by decide +kernel
private theorem M11L60G4H9J14 : (check10ForLg1g9g2 11 60 4 9) 14 = true := by decide +kernel
private theorem M11L60G4H9J15 : (check10ForLg1g9g2 11 60 4 9) 15 = true := by decide +kernel
private theorem M11L60G4H9J16 : (check10ForLg1g9g2 11 60 4 9) 16 = true := by decide +kernel
private theorem M11L60G4H9J17 : (check10ForLg1g9g2 11 60 4 9) 17 = true := by decide +kernel
private theorem M11L60G4H9J18 : (check10ForLg1g9g2 11 60 4 9) 18 = true := by decide +kernel
private theorem M11L60G4H9J19 : (check10ForLg1g9g2 11 60 4 9) 19 = true := by decide +kernel
private theorem M11L60G4H9J20 : (check10ForLg1g9g2 11 60 4 9) 20 = true := by decide +kernel
theorem M11L60G4H9 : check10ForLg1g9 11 60 4 9 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 60 4 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 19) (s := 1) M11L60G4H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 18) (s := 2) M11L60G4H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 17) (s := 3) M11L60G4H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 16) (s := 4) M11L60G4H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 15) (s := 5) M11L60G4H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 14) (s := 6) M11L60G4H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 13) (s := 7) M11L60G4H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 12) (s := 8) M11L60G4H9J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 11) (s := 9) M11L60G4H9J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 10) (s := 10) M11L60G4H9J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 9) (s := 11) M11L60G4H9J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 8) (s := 12) M11L60G4H9J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 7) (s := 13) M11L60G4H9J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 6) (s := 14) M11L60G4H9J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 5) (s := 15) M11L60G4H9J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 4) (s := 16) M11L60G4H9J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 3) (s := 17) M11L60G4H9J17 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 2) (s := 18) M11L60G4H9J18 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 1) (s := 19) M11L60G4H9J19 (rangeStep (f := (check10ForLg1g9g2 11 60 4 9)) (n := 0) (s := 20) M11L60G4H9J20 (rangeEnd (check10ForLg1g9g2 11 60 4 9) 21))))))))))))))))))))
theorem M11L60G4H9_half : (if 4 < 9 then check10ForLg1g9 11 60 4 9 else true) = true := by exact M11L60G4H9
private theorem M11L60G4H10J1 : (check10ForLg1g9g2 11 60 4 10) 1 = true := by decide +kernel
private theorem M11L60G4H10J2 : (check10ForLg1g9g2 11 60 4 10) 2 = true := by decide +kernel
private theorem M11L60G4H10J3 : (check10ForLg1g9g2 11 60 4 10) 3 = true := by decide +kernel
private theorem M11L60G4H10J4 : (check10ForLg1g9g2 11 60 4 10) 4 = true := by decide +kernel
private theorem M11L60G4H10J5 : (check10ForLg1g9g2 11 60 4 10) 5 = true := by decide +kernel
private theorem M11L60G4H10J6 : (check10ForLg1g9g2 11 60 4 10) 6 = true := by decide +kernel
private theorem M11L60G4H10J7 : (check10ForLg1g9g2 11 60 4 10) 7 = true := by decide +kernel
private theorem M11L60G4H10J8 : (check10ForLg1g9g2 11 60 4 10) 8 = true := by decide +kernel
private theorem M11L60G4H10J9 : (check10ForLg1g9g2 11 60 4 10) 9 = true := by decide +kernel
private theorem M11L60G4H10J10 : (check10ForLg1g9g2 11 60 4 10) 10 = true := by decide +kernel
private theorem M11L60G4H10J11 : (check10ForLg1g9g2 11 60 4 10) 11 = true := by decide +kernel
private theorem M11L60G4H10J12 : (check10ForLg1g9g2 11 60 4 10) 12 = true := by decide +kernel
private theorem M11L60G4H10J13 : (check10ForLg1g9g2 11 60 4 10) 13 = true := by decide +kernel
private theorem M11L60G4H10J14 : (check10ForLg1g9g2 11 60 4 10) 14 = true := by decide +kernel
private theorem M11L60G4H10J15 : (check10ForLg1g9g2 11 60 4 10) 15 = true := by decide +kernel
private theorem M11L60G4H10J16 : (check10ForLg1g9g2 11 60 4 10) 16 = true := by decide +kernel
private theorem M11L60G4H10J17 : (check10ForLg1g9g2 11 60 4 10) 17 = true := by decide +kernel
theorem M11L60G4H10 : check10ForLg1g9 11 60 4 10 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 60 4 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 16) (s := 1) M11L60G4H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 15) (s := 2) M11L60G4H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 14) (s := 3) M11L60G4H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 13) (s := 4) M11L60G4H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 12) (s := 5) M11L60G4H10J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 11) (s := 6) M11L60G4H10J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 10) (s := 7) M11L60G4H10J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 9) (s := 8) M11L60G4H10J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 8) (s := 9) M11L60G4H10J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 7) (s := 10) M11L60G4H10J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 6) (s := 11) M11L60G4H10J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 5) (s := 12) M11L60G4H10J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 4) (s := 13) M11L60G4H10J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 3) (s := 14) M11L60G4H10J14 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 2) (s := 15) M11L60G4H10J15 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 1) (s := 16) M11L60G4H10J16 (rangeStep (f := (check10ForLg1g9g2 11 60 4 10)) (n := 0) (s := 17) M11L60G4H10J17 (rangeEnd (check10ForLg1g9g2 11 60 4 10) 18)))))))))))))))))
theorem M11L60G4H10_half : (if 4 < 10 then check10ForLg1g9 11 60 4 10 else true) = true := by exact M11L60G4H10
private theorem M11L60G4H11J1 : (check10ForLg1g9g2 11 60 4 11) 1 = true := by decide +kernel
private theorem M11L60G4H11J2 : (check10ForLg1g9g2 11 60 4 11) 2 = true := by decide +kernel
private theorem M11L60G4H11J3 : (check10ForLg1g9g2 11 60 4 11) 3 = true := by decide +kernel
private theorem M11L60G4H11J4 : (check10ForLg1g9g2 11 60 4 11) 4 = true := by decide +kernel
private theorem M11L60G4H11J5 : (check10ForLg1g9g2 11 60 4 11) 5 = true := by decide +kernel
private theorem M11L60G4H11J6 : (check10ForLg1g9g2 11 60 4 11) 6 = true := by decide +kernel
private theorem M11L60G4H11J7 : (check10ForLg1g9g2 11 60 4 11) 7 = true := by decide +kernel
private theorem M11L60G4H11J8 : (check10ForLg1g9g2 11 60 4 11) 8 = true := by decide +kernel
private theorem M11L60G4H11J9 : (check10ForLg1g9g2 11 60 4 11) 9 = true := by decide +kernel
private theorem M11L60G4H11J10 : (check10ForLg1g9g2 11 60 4 11) 10 = true := by decide +kernel
private theorem M11L60G4H11J11 : (check10ForLg1g9g2 11 60 4 11) 11 = true := by decide +kernel
private theorem M11L60G4H11J12 : (check10ForLg1g9g2 11 60 4 11) 12 = true := by decide +kernel
private theorem M11L60G4H11J13 : (check10ForLg1g9g2 11 60 4 11) 13 = true := by decide +kernel
private theorem M11L60G4H11J14 : (check10ForLg1g9g2 11 60 4 11) 14 = true := by decide +kernel
theorem M11L60G4H11 : check10ForLg1g9 11 60 4 11 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 60 4 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 13) (s := 1) M11L60G4H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 12) (s := 2) M11L60G4H11J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 11) (s := 3) M11L60G4H11J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 10) (s := 4) M11L60G4H11J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 9) (s := 5) M11L60G4H11J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 8) (s := 6) M11L60G4H11J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 7) (s := 7) M11L60G4H11J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 6) (s := 8) M11L60G4H11J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 5) (s := 9) M11L60G4H11J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 4) (s := 10) M11L60G4H11J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 3) (s := 11) M11L60G4H11J11 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 2) (s := 12) M11L60G4H11J12 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 1) (s := 13) M11L60G4H11J13 (rangeStep (f := (check10ForLg1g9g2 11 60 4 11)) (n := 0) (s := 14) M11L60G4H11J14 (rangeEnd (check10ForLg1g9g2 11 60 4 11) 15))))))))))))))
theorem M11L60G4H11_half : (if 4 < 11 then check10ForLg1g9 11 60 4 11 else true) = true := by exact M11L60G4H11
private theorem M11L60G4H12J1 : (check10ForLg1g9g2 11 60 4 12) 1 = true := by decide +kernel
private theorem M11L60G4H12J2 : (check10ForLg1g9g2 11 60 4 12) 2 = true := by decide +kernel
private theorem M11L60G4H12J3 : (check10ForLg1g9g2 11 60 4 12) 3 = true := by decide +kernel
private theorem M11L60G4H12J4 : (check10ForLg1g9g2 11 60 4 12) 4 = true := by decide +kernel
private theorem M11L60G4H12J5 : (check10ForLg1g9g2 11 60 4 12) 5 = true := by decide +kernel
private theorem M11L60G4H12J6 : (check10ForLg1g9g2 11 60 4 12) 6 = true := by decide +kernel
private theorem M11L60G4H12J7 : (check10ForLg1g9g2 11 60 4 12) 7 = true := by decide +kernel
private theorem M11L60G4H12J8 : (check10ForLg1g9g2 11 60 4 12) 8 = true := by decide +kernel
private theorem M11L60G4H12J9 : (check10ForLg1g9g2 11 60 4 12) 9 = true := by decide +kernel
private theorem M11L60G4H12J10 : (check10ForLg1g9g2 11 60 4 12) 10 = true := by decide +kernel
private theorem M11L60G4H12J11 : (check10ForLg1g9g2 11 60 4 12) 11 = true := by decide +kernel
theorem M11L60G4H12 : check10ForLg1g9 11 60 4 12 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 60 4 12) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 10) (s := 1) M11L60G4H12J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 9) (s := 2) M11L60G4H12J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 8) (s := 3) M11L60G4H12J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 7) (s := 4) M11L60G4H12J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 6) (s := 5) M11L60G4H12J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 5) (s := 6) M11L60G4H12J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 4) (s := 7) M11L60G4H12J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 3) (s := 8) M11L60G4H12J8 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 2) (s := 9) M11L60G4H12J9 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 1) (s := 10) M11L60G4H12J10 (rangeStep (f := (check10ForLg1g9g2 11 60 4 12)) (n := 0) (s := 11) M11L60G4H12J11 (rangeEnd (check10ForLg1g9g2 11 60 4 12) 12)))))))))))
theorem M11L60G4H12_half : (if 4 < 12 then check10ForLg1g9 11 60 4 12 else true) = true := by exact M11L60G4H12
private theorem M11L60G4H13J1 : (check10ForLg1g9g2 11 60 4 13) 1 = true := by decide +kernel
private theorem M11L60G4H13J2 : (check10ForLg1g9g2 11 60 4 13) 2 = true := by decide +kernel
private theorem M11L60G4H13J3 : (check10ForLg1g9g2 11 60 4 13) 3 = true := by decide +kernel
private theorem M11L60G4H13J4 : (check10ForLg1g9g2 11 60 4 13) 4 = true := by decide +kernel
private theorem M11L60G4H13J5 : (check10ForLg1g9g2 11 60 4 13) 5 = true := by decide +kernel
private theorem M11L60G4H13J6 : (check10ForLg1g9g2 11 60 4 13) 6 = true := by decide +kernel
private theorem M11L60G4H13J7 : (check10ForLg1g9g2 11 60 4 13) 7 = true := by decide +kernel
private theorem M11L60G4H13J8 : (check10ForLg1g9g2 11 60 4 13) 8 = true := by decide +kernel
theorem M11L60G4H13 : check10ForLg1g9 11 60 4 13 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 4 13) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 7) (s := 1) M11L60G4H13J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 6) (s := 2) M11L60G4H13J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 5) (s := 3) M11L60G4H13J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 4) (s := 4) M11L60G4H13J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 3) (s := 5) M11L60G4H13J5 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 2) (s := 6) M11L60G4H13J6 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 1) (s := 7) M11L60G4H13J7 (rangeStep (f := (check10ForLg1g9g2 11 60 4 13)) (n := 0) (s := 8) M11L60G4H13J8 (rangeEnd (check10ForLg1g9g2 11 60 4 13) 9))))))))
theorem M11L60G4H13_half : (if 4 < 13 then check10ForLg1g9 11 60 4 13 else true) = true := by exact M11L60G4H13
private theorem M11L60G4H14J1 : (check10ForLg1g9g2 11 60 4 14) 1 = true := by decide +kernel
private theorem M11L60G4H14J2 : (check10ForLg1g9g2 11 60 4 14) 2 = true := by decide +kernel
private theorem M11L60G4H14J3 : (check10ForLg1g9g2 11 60 4 14) 3 = true := by decide +kernel
private theorem M11L60G4H14J4 : (check10ForLg1g9g2 11 60 4 14) 4 = true := by decide +kernel
private theorem M11L60G4H14J5 : (check10ForLg1g9g2 11 60 4 14) 5 = true := by decide +kernel
theorem M11L60G4H14 : check10ForLg1g9 11 60 4 14 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 4 14) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 14)) (n := 4) (s := 1) M11L60G4H14J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 14)) (n := 3) (s := 2) M11L60G4H14J2 (rangeStep (f := (check10ForLg1g9g2 11 60 4 14)) (n := 2) (s := 3) M11L60G4H14J3 (rangeStep (f := (check10ForLg1g9g2 11 60 4 14)) (n := 1) (s := 4) M11L60G4H14J4 (rangeStep (f := (check10ForLg1g9g2 11 60 4 14)) (n := 0) (s := 5) M11L60G4H14J5 (rangeEnd (check10ForLg1g9g2 11 60 4 14) 6)))))
theorem M11L60G4H14_half : (if 4 < 14 then check10ForLg1g9 11 60 4 14 else true) = true := by exact M11L60G4H14
private theorem M11L60G4H15J1 : (check10ForLg1g9g2 11 60 4 15) 1 = true := by decide +kernel
private theorem M11L60G4H15J2 : (check10ForLg1g9g2 11 60 4 15) 2 = true := by decide +kernel
theorem M11L60G4H15 : check10ForLg1g9 11 60 4 15 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 4 15) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 4 15)) (n := 1) (s := 1) M11L60G4H15J1 (rangeStep (f := (check10ForLg1g9g2 11 60 4 15)) (n := 0) (s := 2) M11L60G4H15J2 (rangeEnd (check10ForLg1g9g2 11 60 4 15) 3))
theorem M11L60G4H15_half : (if 4 < 15 then check10ForLg1g9 11 60 4 15 else true) = true := by exact M11L60G4H15
theorem M11L60G4_ok : allRange 1 15 (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true) = true := by
  change allRangeGo 15 1 (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 14) (s := 1) M11L60G4H1_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 13) (s := 2) M11L60G4H2_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 12) (s := 3) M11L60G4H3_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 11) (s := 4) M11L60G4H4_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 10) (s := 5) M11L60G4H5_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 9) (s := 6) M11L60G4H6_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 8) (s := 7) M11L60G4H7_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 7) (s := 8) M11L60G4H8_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 6) (s := 9) M11L60G4H9_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 5) (s := 10) M11L60G4H10_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 4) (s := 11) M11L60G4H11_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 3) (s := 12) M11L60G4H12_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 2) (s := 13) M11L60G4H13_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 1) (s := 14) M11L60G4H14_half (rangeStep (f := (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true)) (n := 0) (s := 15) M11L60G4H15_half (rangeEnd (fun g9 => if 4 < g9 then check10ForLg1g9 11 60 4 g9 else true) 16)))))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G5H1_half : (if 5 < 1 then check10ForLg1g9 11 60 5 1 else true) = true := by rfl
theorem M11L60G5H2_half : (if 5 < 2 then check10ForLg1g9 11 60 5 2 else true) = true := by rfl
theorem M11L60G5H3_half : (if 5 < 3 then check10ForLg1g9 11 60 5 3 else true) = true := by rfl
theorem M11L60G5H4_half : (if 5 < 4 then check10ForLg1g9 11 60 5 4 else true) = true := by rfl
theorem M11L60G5H5_half : (if 5 < 5 then check10ForLg1g9 11 60 5 5 else true) = true := by rfl
private theorem M11L60G5H6J1 : (check10ForLg1g9g2 11 60 5 6) 1 = true := by decide +kernel
private theorem M11L60G5H6J2 : (check10ForLg1g9g2 11 60 5 6) 2 = true := by decide +kernel
private theorem M11L60G5H6J3 : (check10ForLg1g9g2 11 60 5 6) 3 = true := by decide +kernel
private theorem M11L60G5H6J4 : (check10ForLg1g9g2 11 60 5 6) 4 = true := by decide +kernel
private theorem M11L60G5H6J5 : (check10ForLg1g9g2 11 60 5 6) 5 = true := by decide +kernel
private theorem M11L60G5H6J6 : (check10ForLg1g9g2 11 60 5 6) 6 = true := by decide +kernel
private theorem M11L60G5H6J7 : (check10ForLg1g9g2 11 60 5 6) 7 = true := by decide +kernel
private theorem M11L60G5H6J8 : (check10ForLg1g9g2 11 60 5 6) 8 = true := by decide +kernel
private theorem M11L60G5H6J9 : (check10ForLg1g9g2 11 60 5 6) 9 = true := by decide +kernel
private theorem M11L60G5H6J10 : (check10ForLg1g9g2 11 60 5 6) 10 = true := by decide +kernel
private theorem M11L60G5H6J11 : (check10ForLg1g9g2 11 60 5 6) 11 = true := by decide +kernel
private theorem M11L60G5H6J12 : (check10ForLg1g9g2 11 60 5 6) 12 = true := by decide +kernel
private theorem M11L60G5H6J13 : (check10ForLg1g9g2 11 60 5 6) 13 = true := by decide +kernel
private theorem M11L60G5H6J14 : (check10ForLg1g9g2 11 60 5 6) 14 = true := by decide +kernel
private theorem M11L60G5H6J15 : (check10ForLg1g9g2 11 60 5 6) 15 = true := by decide +kernel
private theorem M11L60G5H6J16 : (check10ForLg1g9g2 11 60 5 6) 16 = true := by decide +kernel
private theorem M11L60G5H6J17 : (check10ForLg1g9g2 11 60 5 6) 17 = true := by decide +kernel
private theorem M11L60G5H6J18 : (check10ForLg1g9g2 11 60 5 6) 18 = true := by decide +kernel
private theorem M11L60G5H6J19 : (check10ForLg1g9g2 11 60 5 6) 19 = true := by decide +kernel
private theorem M11L60G5H6J20 : (check10ForLg1g9g2 11 60 5 6) 20 = true := by decide +kernel
private theorem M11L60G5H6J21 : (check10ForLg1g9g2 11 60 5 6) 21 = true := by decide +kernel
private theorem M11L60G5H6J22 : (check10ForLg1g9g2 11 60 5 6) 22 = true := by decide +kernel
private theorem M11L60G5H6J23 : (check10ForLg1g9g2 11 60 5 6) 23 = true := by decide +kernel
private theorem M11L60G5H6J24 : (check10ForLg1g9g2 11 60 5 6) 24 = true := by decide +kernel
private theorem M11L60G5H6J25 : (check10ForLg1g9g2 11 60 5 6) 25 = true := by decide +kernel
private theorem M11L60G5H6J26 : (check10ForLg1g9g2 11 60 5 6) 26 = true := by decide +kernel
theorem M11L60G5H6 : check10ForLg1g9 11 60 5 6 = true := by
  change allRangeGo 26 1 (check10ForLg1g9g2 11 60 5 6) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 25) (s := 1) M11L60G5H6J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 24) (s := 2) M11L60G5H6J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 23) (s := 3) M11L60G5H6J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 22) (s := 4) M11L60G5H6J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 21) (s := 5) M11L60G5H6J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 20) (s := 6) M11L60G5H6J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 19) (s := 7) M11L60G5H6J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 18) (s := 8) M11L60G5H6J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 17) (s := 9) M11L60G5H6J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 16) (s := 10) M11L60G5H6J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 15) (s := 11) M11L60G5H6J11 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 14) (s := 12) M11L60G5H6J12 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 13) (s := 13) M11L60G5H6J13 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 12) (s := 14) M11L60G5H6J14 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 11) (s := 15) M11L60G5H6J15 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 10) (s := 16) M11L60G5H6J16 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 9) (s := 17) M11L60G5H6J17 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 8) (s := 18) M11L60G5H6J18 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 7) (s := 19) M11L60G5H6J19 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 6) (s := 20) M11L60G5H6J20 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 5) (s := 21) M11L60G5H6J21 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 4) (s := 22) M11L60G5H6J22 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 3) (s := 23) M11L60G5H6J23 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 2) (s := 24) M11L60G5H6J24 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 1) (s := 25) M11L60G5H6J25 (rangeStep (f := (check10ForLg1g9g2 11 60 5 6)) (n := 0) (s := 26) M11L60G5H6J26 (rangeEnd (check10ForLg1g9g2 11 60 5 6) 27))))))))))))))))))))))))))
theorem M11L60G5H6_half : (if 5 < 6 then check10ForLg1g9 11 60 5 6 else true) = true := by exact M11L60G5H6
private theorem M11L60G5H7J1 : (check10ForLg1g9g2 11 60 5 7) 1 = true := by decide +kernel
private theorem M11L60G5H7J2 : (check10ForLg1g9g2 11 60 5 7) 2 = true := by decide +kernel
private theorem M11L60G5H7J3 : (check10ForLg1g9g2 11 60 5 7) 3 = true := by decide +kernel
private theorem M11L60G5H7J4 : (check10ForLg1g9g2 11 60 5 7) 4 = true := by decide +kernel
private theorem M11L60G5H7J5 : (check10ForLg1g9g2 11 60 5 7) 5 = true := by decide +kernel
private theorem M11L60G5H7J6 : (check10ForLg1g9g2 11 60 5 7) 6 = true := by decide +kernel
private theorem M11L60G5H7J7 : (check10ForLg1g9g2 11 60 5 7) 7 = true := by decide +kernel
private theorem M11L60G5H7J8 : (check10ForLg1g9g2 11 60 5 7) 8 = true := by decide +kernel
private theorem M11L60G5H7J9 : (check10ForLg1g9g2 11 60 5 7) 9 = true := by decide +kernel
private theorem M11L60G5H7J10 : (check10ForLg1g9g2 11 60 5 7) 10 = true := by decide +kernel
private theorem M11L60G5H7J11 : (check10ForLg1g9g2 11 60 5 7) 11 = true := by decide +kernel
private theorem M11L60G5H7J12 : (check10ForLg1g9g2 11 60 5 7) 12 = true := by decide +kernel
private theorem M11L60G5H7J13 : (check10ForLg1g9g2 11 60 5 7) 13 = true := by decide +kernel
private theorem M11L60G5H7J14 : (check10ForLg1g9g2 11 60 5 7) 14 = true := by decide +kernel
private theorem M11L60G5H7J15 : (check10ForLg1g9g2 11 60 5 7) 15 = true := by decide +kernel
private theorem M11L60G5H7J16 : (check10ForLg1g9g2 11 60 5 7) 16 = true := by decide +kernel
private theorem M11L60G5H7J17 : (check10ForLg1g9g2 11 60 5 7) 17 = true := by decide +kernel
private theorem M11L60G5H7J18 : (check10ForLg1g9g2 11 60 5 7) 18 = true := by decide +kernel
private theorem M11L60G5H7J19 : (check10ForLg1g9g2 11 60 5 7) 19 = true := by decide +kernel
private theorem M11L60G5H7J20 : (check10ForLg1g9g2 11 60 5 7) 20 = true := by decide +kernel
private theorem M11L60G5H7J21 : (check10ForLg1g9g2 11 60 5 7) 21 = true := by decide +kernel
private theorem M11L60G5H7J22 : (check10ForLg1g9g2 11 60 5 7) 22 = true := by decide +kernel
private theorem M11L60G5H7J23 : (check10ForLg1g9g2 11 60 5 7) 23 = true := by decide +kernel
theorem M11L60G5H7 : check10ForLg1g9 11 60 5 7 = true := by
  change allRangeGo 23 1 (check10ForLg1g9g2 11 60 5 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 22) (s := 1) M11L60G5H7J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 21) (s := 2) M11L60G5H7J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 20) (s := 3) M11L60G5H7J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 19) (s := 4) M11L60G5H7J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 18) (s := 5) M11L60G5H7J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 17) (s := 6) M11L60G5H7J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 16) (s := 7) M11L60G5H7J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 15) (s := 8) M11L60G5H7J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 14) (s := 9) M11L60G5H7J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 13) (s := 10) M11L60G5H7J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 12) (s := 11) M11L60G5H7J11 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 11) (s := 12) M11L60G5H7J12 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 10) (s := 13) M11L60G5H7J13 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 9) (s := 14) M11L60G5H7J14 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 8) (s := 15) M11L60G5H7J15 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 7) (s := 16) M11L60G5H7J16 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 6) (s := 17) M11L60G5H7J17 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 5) (s := 18) M11L60G5H7J18 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 4) (s := 19) M11L60G5H7J19 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 3) (s := 20) M11L60G5H7J20 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 2) (s := 21) M11L60G5H7J21 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 1) (s := 22) M11L60G5H7J22 (rangeStep (f := (check10ForLg1g9g2 11 60 5 7)) (n := 0) (s := 23) M11L60G5H7J23 (rangeEnd (check10ForLg1g9g2 11 60 5 7) 24)))))))))))))))))))))))
theorem M11L60G5H7_half : (if 5 < 7 then check10ForLg1g9 11 60 5 7 else true) = true := by exact M11L60G5H7
private theorem M11L60G5H8J1 : (check10ForLg1g9g2 11 60 5 8) 1 = true := by decide +kernel
private theorem M11L60G5H8J2 : (check10ForLg1g9g2 11 60 5 8) 2 = true := by decide +kernel
private theorem M11L60G5H8J3 : (check10ForLg1g9g2 11 60 5 8) 3 = true := by decide +kernel
private theorem M11L60G5H8J4 : (check10ForLg1g9g2 11 60 5 8) 4 = true := by decide +kernel
private theorem M11L60G5H8J5 : (check10ForLg1g9g2 11 60 5 8) 5 = true := by decide +kernel
private theorem M11L60G5H8J6 : (check10ForLg1g9g2 11 60 5 8) 6 = true := by decide +kernel
private theorem M11L60G5H8J7 : (check10ForLg1g9g2 11 60 5 8) 7 = true := by decide +kernel
private theorem M11L60G5H8J8 : (check10ForLg1g9g2 11 60 5 8) 8 = true := by decide +kernel
private theorem M11L60G5H8J9 : (check10ForLg1g9g2 11 60 5 8) 9 = true := by decide +kernel
private theorem M11L60G5H8J10 : (check10ForLg1g9g2 11 60 5 8) 10 = true := by decide +kernel
private theorem M11L60G5H8J11 : (check10ForLg1g9g2 11 60 5 8) 11 = true := by decide +kernel
private theorem M11L60G5H8J12 : (check10ForLg1g9g2 11 60 5 8) 12 = true := by decide +kernel
private theorem M11L60G5H8J13 : (check10ForLg1g9g2 11 60 5 8) 13 = true := by decide +kernel
private theorem M11L60G5H8J14 : (check10ForLg1g9g2 11 60 5 8) 14 = true := by decide +kernel
private theorem M11L60G5H8J15 : (check10ForLg1g9g2 11 60 5 8) 15 = true := by decide +kernel
private theorem M11L60G5H8J16 : (check10ForLg1g9g2 11 60 5 8) 16 = true := by decide +kernel
private theorem M11L60G5H8J17 : (check10ForLg1g9g2 11 60 5 8) 17 = true := by decide +kernel
private theorem M11L60G5H8J18 : (check10ForLg1g9g2 11 60 5 8) 18 = true := by decide +kernel
private theorem M11L60G5H8J19 : (check10ForLg1g9g2 11 60 5 8) 19 = true := by decide +kernel
private theorem M11L60G5H8J20 : (check10ForLg1g9g2 11 60 5 8) 20 = true := by decide +kernel
theorem M11L60G5H8 : check10ForLg1g9 11 60 5 8 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 60 5 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 19) (s := 1) M11L60G5H8J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 18) (s := 2) M11L60G5H8J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 17) (s := 3) M11L60G5H8J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 16) (s := 4) M11L60G5H8J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 15) (s := 5) M11L60G5H8J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 14) (s := 6) M11L60G5H8J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 13) (s := 7) M11L60G5H8J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 12) (s := 8) M11L60G5H8J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 11) (s := 9) M11L60G5H8J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 10) (s := 10) M11L60G5H8J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 9) (s := 11) M11L60G5H8J11 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 8) (s := 12) M11L60G5H8J12 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 7) (s := 13) M11L60G5H8J13 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 6) (s := 14) M11L60G5H8J14 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 5) (s := 15) M11L60G5H8J15 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 4) (s := 16) M11L60G5H8J16 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 3) (s := 17) M11L60G5H8J17 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 2) (s := 18) M11L60G5H8J18 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 1) (s := 19) M11L60G5H8J19 (rangeStep (f := (check10ForLg1g9g2 11 60 5 8)) (n := 0) (s := 20) M11L60G5H8J20 (rangeEnd (check10ForLg1g9g2 11 60 5 8) 21))))))))))))))))))))
theorem M11L60G5H8_half : (if 5 < 8 then check10ForLg1g9 11 60 5 8 else true) = true := by exact M11L60G5H8
private theorem M11L60G5H9J1 : (check10ForLg1g9g2 11 60 5 9) 1 = true := by decide +kernel
private theorem M11L60G5H9J2 : (check10ForLg1g9g2 11 60 5 9) 2 = true := by decide +kernel
private theorem M11L60G5H9J3 : (check10ForLg1g9g2 11 60 5 9) 3 = true := by decide +kernel
private theorem M11L60G5H9J4 : (check10ForLg1g9g2 11 60 5 9) 4 = true := by decide +kernel
private theorem M11L60G5H9J5 : (check10ForLg1g9g2 11 60 5 9) 5 = true := by decide +kernel
private theorem M11L60G5H9J6 : (check10ForLg1g9g2 11 60 5 9) 6 = true := by decide +kernel
private theorem M11L60G5H9J7 : (check10ForLg1g9g2 11 60 5 9) 7 = true := by decide +kernel
private theorem M11L60G5H9J8 : (check10ForLg1g9g2 11 60 5 9) 8 = true := by decide +kernel
private theorem M11L60G5H9J9 : (check10ForLg1g9g2 11 60 5 9) 9 = true := by decide +kernel
private theorem M11L60G5H9J10 : (check10ForLg1g9g2 11 60 5 9) 10 = true := by decide +kernel
private theorem M11L60G5H9J11 : (check10ForLg1g9g2 11 60 5 9) 11 = true := by decide +kernel
private theorem M11L60G5H9J12 : (check10ForLg1g9g2 11 60 5 9) 12 = true := by decide +kernel
private theorem M11L60G5H9J13 : (check10ForLg1g9g2 11 60 5 9) 13 = true := by decide +kernel
private theorem M11L60G5H9J14 : (check10ForLg1g9g2 11 60 5 9) 14 = true := by decide +kernel
private theorem M11L60G5H9J15 : (check10ForLg1g9g2 11 60 5 9) 15 = true := by decide +kernel
private theorem M11L60G5H9J16 : (check10ForLg1g9g2 11 60 5 9) 16 = true := by decide +kernel
private theorem M11L60G5H9J17 : (check10ForLg1g9g2 11 60 5 9) 17 = true := by decide +kernel
theorem M11L60G5H9 : check10ForLg1g9 11 60 5 9 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 60 5 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 16) (s := 1) M11L60G5H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 15) (s := 2) M11L60G5H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 14) (s := 3) M11L60G5H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 13) (s := 4) M11L60G5H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 12) (s := 5) M11L60G5H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 11) (s := 6) M11L60G5H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 10) (s := 7) M11L60G5H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 9) (s := 8) M11L60G5H9J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 8) (s := 9) M11L60G5H9J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 7) (s := 10) M11L60G5H9J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 6) (s := 11) M11L60G5H9J11 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 5) (s := 12) M11L60G5H9J12 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 4) (s := 13) M11L60G5H9J13 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 3) (s := 14) M11L60G5H9J14 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 2) (s := 15) M11L60G5H9J15 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 1) (s := 16) M11L60G5H9J16 (rangeStep (f := (check10ForLg1g9g2 11 60 5 9)) (n := 0) (s := 17) M11L60G5H9J17 (rangeEnd (check10ForLg1g9g2 11 60 5 9) 18)))))))))))))))))
theorem M11L60G5H9_half : (if 5 < 9 then check10ForLg1g9 11 60 5 9 else true) = true := by exact M11L60G5H9
private theorem M11L60G5H10J1 : (check10ForLg1g9g2 11 60 5 10) 1 = true := by decide +kernel
private theorem M11L60G5H10J2 : (check10ForLg1g9g2 11 60 5 10) 2 = true := by decide +kernel
private theorem M11L60G5H10J3 : (check10ForLg1g9g2 11 60 5 10) 3 = true := by decide +kernel
private theorem M11L60G5H10J4 : (check10ForLg1g9g2 11 60 5 10) 4 = true := by decide +kernel
private theorem M11L60G5H10J5 : (check10ForLg1g9g2 11 60 5 10) 5 = true := by decide +kernel
private theorem M11L60G5H10J6 : (check10ForLg1g9g2 11 60 5 10) 6 = true := by decide +kernel
private theorem M11L60G5H10J7 : (check10ForLg1g9g2 11 60 5 10) 7 = true := by decide +kernel
private theorem M11L60G5H10J8 : (check10ForLg1g9g2 11 60 5 10) 8 = true := by decide +kernel
private theorem M11L60G5H10J9 : (check10ForLg1g9g2 11 60 5 10) 9 = true := by decide +kernel
private theorem M11L60G5H10J10 : (check10ForLg1g9g2 11 60 5 10) 10 = true := by decide +kernel
private theorem M11L60G5H10J11 : (check10ForLg1g9g2 11 60 5 10) 11 = true := by decide +kernel
private theorem M11L60G5H10J12 : (check10ForLg1g9g2 11 60 5 10) 12 = true := by decide +kernel
private theorem M11L60G5H10J13 : (check10ForLg1g9g2 11 60 5 10) 13 = true := by decide +kernel
private theorem M11L60G5H10J14 : (check10ForLg1g9g2 11 60 5 10) 14 = true := by decide +kernel
theorem M11L60G5H10 : check10ForLg1g9 11 60 5 10 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 60 5 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 13) (s := 1) M11L60G5H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 12) (s := 2) M11L60G5H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 11) (s := 3) M11L60G5H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 10) (s := 4) M11L60G5H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 9) (s := 5) M11L60G5H10J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 8) (s := 6) M11L60G5H10J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 7) (s := 7) M11L60G5H10J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 6) (s := 8) M11L60G5H10J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 5) (s := 9) M11L60G5H10J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 4) (s := 10) M11L60G5H10J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 3) (s := 11) M11L60G5H10J11 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 2) (s := 12) M11L60G5H10J12 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 1) (s := 13) M11L60G5H10J13 (rangeStep (f := (check10ForLg1g9g2 11 60 5 10)) (n := 0) (s := 14) M11L60G5H10J14 (rangeEnd (check10ForLg1g9g2 11 60 5 10) 15))))))))))))))
theorem M11L60G5H10_half : (if 5 < 10 then check10ForLg1g9 11 60 5 10 else true) = true := by exact M11L60G5H10
private theorem M11L60G5H11J1 : (check10ForLg1g9g2 11 60 5 11) 1 = true := by decide +kernel
private theorem M11L60G5H11J2 : (check10ForLg1g9g2 11 60 5 11) 2 = true := by decide +kernel
private theorem M11L60G5H11J3 : (check10ForLg1g9g2 11 60 5 11) 3 = true := by decide +kernel
private theorem M11L60G5H11J4 : (check10ForLg1g9g2 11 60 5 11) 4 = true := by decide +kernel
private theorem M11L60G5H11J5 : (check10ForLg1g9g2 11 60 5 11) 5 = true := by decide +kernel
private theorem M11L60G5H11J6 : (check10ForLg1g9g2 11 60 5 11) 6 = true := by decide +kernel
private theorem M11L60G5H11J7 : (check10ForLg1g9g2 11 60 5 11) 7 = true := by decide +kernel
private theorem M11L60G5H11J8 : (check10ForLg1g9g2 11 60 5 11) 8 = true := by decide +kernel
private theorem M11L60G5H11J9 : (check10ForLg1g9g2 11 60 5 11) 9 = true := by decide +kernel
private theorem M11L60G5H11J10 : (check10ForLg1g9g2 11 60 5 11) 10 = true := by decide +kernel
private theorem M11L60G5H11J11 : (check10ForLg1g9g2 11 60 5 11) 11 = true := by decide +kernel
theorem M11L60G5H11 : check10ForLg1g9 11 60 5 11 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 60 5 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 10) (s := 1) M11L60G5H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 9) (s := 2) M11L60G5H11J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 8) (s := 3) M11L60G5H11J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 7) (s := 4) M11L60G5H11J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 6) (s := 5) M11L60G5H11J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 5) (s := 6) M11L60G5H11J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 4) (s := 7) M11L60G5H11J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 3) (s := 8) M11L60G5H11J8 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 2) (s := 9) M11L60G5H11J9 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 1) (s := 10) M11L60G5H11J10 (rangeStep (f := (check10ForLg1g9g2 11 60 5 11)) (n := 0) (s := 11) M11L60G5H11J11 (rangeEnd (check10ForLg1g9g2 11 60 5 11) 12)))))))))))
theorem M11L60G5H11_half : (if 5 < 11 then check10ForLg1g9 11 60 5 11 else true) = true := by exact M11L60G5H11
private theorem M11L60G5H12J1 : (check10ForLg1g9g2 11 60 5 12) 1 = true := by decide +kernel
private theorem M11L60G5H12J2 : (check10ForLg1g9g2 11 60 5 12) 2 = true := by decide +kernel
private theorem M11L60G5H12J3 : (check10ForLg1g9g2 11 60 5 12) 3 = true := by decide +kernel
private theorem M11L60G5H12J4 : (check10ForLg1g9g2 11 60 5 12) 4 = true := by decide +kernel
private theorem M11L60G5H12J5 : (check10ForLg1g9g2 11 60 5 12) 5 = true := by decide +kernel
private theorem M11L60G5H12J6 : (check10ForLg1g9g2 11 60 5 12) 6 = true := by decide +kernel
private theorem M11L60G5H12J7 : (check10ForLg1g9g2 11 60 5 12) 7 = true := by decide +kernel
private theorem M11L60G5H12J8 : (check10ForLg1g9g2 11 60 5 12) 8 = true := by decide +kernel
theorem M11L60G5H12 : check10ForLg1g9 11 60 5 12 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 5 12) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 7) (s := 1) M11L60G5H12J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 6) (s := 2) M11L60G5H12J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 5) (s := 3) M11L60G5H12J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 4) (s := 4) M11L60G5H12J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 3) (s := 5) M11L60G5H12J5 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 2) (s := 6) M11L60G5H12J6 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 1) (s := 7) M11L60G5H12J7 (rangeStep (f := (check10ForLg1g9g2 11 60 5 12)) (n := 0) (s := 8) M11L60G5H12J8 (rangeEnd (check10ForLg1g9g2 11 60 5 12) 9))))))))
theorem M11L60G5H12_half : (if 5 < 12 then check10ForLg1g9 11 60 5 12 else true) = true := by exact M11L60G5H12
private theorem M11L60G5H13J1 : (check10ForLg1g9g2 11 60 5 13) 1 = true := by decide +kernel
private theorem M11L60G5H13J2 : (check10ForLg1g9g2 11 60 5 13) 2 = true := by decide +kernel
private theorem M11L60G5H13J3 : (check10ForLg1g9g2 11 60 5 13) 3 = true := by decide +kernel
private theorem M11L60G5H13J4 : (check10ForLg1g9g2 11 60 5 13) 4 = true := by decide +kernel
private theorem M11L60G5H13J5 : (check10ForLg1g9g2 11 60 5 13) 5 = true := by decide +kernel
theorem M11L60G5H13 : check10ForLg1g9 11 60 5 13 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 5 13) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 13)) (n := 4) (s := 1) M11L60G5H13J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 13)) (n := 3) (s := 2) M11L60G5H13J2 (rangeStep (f := (check10ForLg1g9g2 11 60 5 13)) (n := 2) (s := 3) M11L60G5H13J3 (rangeStep (f := (check10ForLg1g9g2 11 60 5 13)) (n := 1) (s := 4) M11L60G5H13J4 (rangeStep (f := (check10ForLg1g9g2 11 60 5 13)) (n := 0) (s := 5) M11L60G5H13J5 (rangeEnd (check10ForLg1g9g2 11 60 5 13) 6)))))
theorem M11L60G5H13_half : (if 5 < 13 then check10ForLg1g9 11 60 5 13 else true) = true := by exact M11L60G5H13
private theorem M11L60G5H14J1 : (check10ForLg1g9g2 11 60 5 14) 1 = true := by decide +kernel
private theorem M11L60G5H14J2 : (check10ForLg1g9g2 11 60 5 14) 2 = true := by decide +kernel
theorem M11L60G5H14 : check10ForLg1g9 11 60 5 14 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 5 14) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 5 14)) (n := 1) (s := 1) M11L60G5H14J1 (rangeStep (f := (check10ForLg1g9g2 11 60 5 14)) (n := 0) (s := 2) M11L60G5H14J2 (rangeEnd (check10ForLg1g9g2 11 60 5 14) 3))
theorem M11L60G5H14_half : (if 5 < 14 then check10ForLg1g9 11 60 5 14 else true) = true := by exact M11L60G5H14
theorem M11L60G5_ok : allRange 1 14 (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true) = true := by
  change allRangeGo 14 1 (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 13) (s := 1) M11L60G5H1_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 12) (s := 2) M11L60G5H2_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 11) (s := 3) M11L60G5H3_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 10) (s := 4) M11L60G5H4_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 9) (s := 5) M11L60G5H5_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 8) (s := 6) M11L60G5H6_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 7) (s := 7) M11L60G5H7_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 6) (s := 8) M11L60G5H8_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 5) (s := 9) M11L60G5H9_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 4) (s := 10) M11L60G5H10_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 3) (s := 11) M11L60G5H11_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 2) (s := 12) M11L60G5H12_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 1) (s := 13) M11L60G5H13_half (rangeStep (f := (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true)) (n := 0) (s := 14) M11L60G5H14_half (rangeEnd (fun g9 => if 5 < g9 then check10ForLg1g9 11 60 5 g9 else true) 15))))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G6H1_half : (if 6 < 1 then check10ForLg1g9 11 60 6 1 else true) = true := by rfl
theorem M11L60G6H2_half : (if 6 < 2 then check10ForLg1g9 11 60 6 2 else true) = true := by rfl
theorem M11L60G6H3_half : (if 6 < 3 then check10ForLg1g9 11 60 6 3 else true) = true := by rfl
theorem M11L60G6H4_half : (if 6 < 4 then check10ForLg1g9 11 60 6 4 else true) = true := by rfl
theorem M11L60G6H5_half : (if 6 < 5 then check10ForLg1g9 11 60 6 5 else true) = true := by rfl
theorem M11L60G6H6_half : (if 6 < 6 then check10ForLg1g9 11 60 6 6 else true) = true := by rfl
private theorem M11L60G6H7J1 : (check10ForLg1g9g2 11 60 6 7) 1 = true := by decide +kernel
private theorem M11L60G6H7J2 : (check10ForLg1g9g2 11 60 6 7) 2 = true := by decide +kernel
private theorem M11L60G6H7J3 : (check10ForLg1g9g2 11 60 6 7) 3 = true := by decide +kernel
private theorem M11L60G6H7J4 : (check10ForLg1g9g2 11 60 6 7) 4 = true := by decide +kernel
private theorem M11L60G6H7J5 : (check10ForLg1g9g2 11 60 6 7) 5 = true := by decide +kernel
private theorem M11L60G6H7J6 : (check10ForLg1g9g2 11 60 6 7) 6 = true := by decide +kernel
private theorem M11L60G6H7J7 : (check10ForLg1g9g2 11 60 6 7) 7 = true := by decide +kernel
private theorem M11L60G6H7J8 : (check10ForLg1g9g2 11 60 6 7) 8 = true := by decide +kernel
private theorem M11L60G6H7J9 : (check10ForLg1g9g2 11 60 6 7) 9 = true := by decide +kernel
private theorem M11L60G6H7J10 : (check10ForLg1g9g2 11 60 6 7) 10 = true := by decide +kernel
private theorem M11L60G6H7J11 : (check10ForLg1g9g2 11 60 6 7) 11 = true := by decide +kernel
private theorem M11L60G6H7J12 : (check10ForLg1g9g2 11 60 6 7) 12 = true := by decide +kernel
private theorem M11L60G6H7J13 : (check10ForLg1g9g2 11 60 6 7) 13 = true := by decide +kernel
private theorem M11L60G6H7J14 : (check10ForLg1g9g2 11 60 6 7) 14 = true := by decide +kernel
private theorem M11L60G6H7J15 : (check10ForLg1g9g2 11 60 6 7) 15 = true := by decide +kernel
private theorem M11L60G6H7J16 : (check10ForLg1g9g2 11 60 6 7) 16 = true := by decide +kernel
private theorem M11L60G6H7J17 : (check10ForLg1g9g2 11 60 6 7) 17 = true := by decide +kernel
private theorem M11L60G6H7J18 : (check10ForLg1g9g2 11 60 6 7) 18 = true := by decide +kernel
private theorem M11L60G6H7J19 : (check10ForLg1g9g2 11 60 6 7) 19 = true := by decide +kernel
private theorem M11L60G6H7J20 : (check10ForLg1g9g2 11 60 6 7) 20 = true := by decide +kernel
theorem M11L60G6H7 : check10ForLg1g9 11 60 6 7 = true := by
  change allRangeGo 20 1 (check10ForLg1g9g2 11 60 6 7) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 19) (s := 1) M11L60G6H7J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 18) (s := 2) M11L60G6H7J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 17) (s := 3) M11L60G6H7J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 16) (s := 4) M11L60G6H7J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 15) (s := 5) M11L60G6H7J5 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 14) (s := 6) M11L60G6H7J6 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 13) (s := 7) M11L60G6H7J7 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 12) (s := 8) M11L60G6H7J8 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 11) (s := 9) M11L60G6H7J9 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 10) (s := 10) M11L60G6H7J10 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 9) (s := 11) M11L60G6H7J11 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 8) (s := 12) M11L60G6H7J12 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 7) (s := 13) M11L60G6H7J13 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 6) (s := 14) M11L60G6H7J14 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 5) (s := 15) M11L60G6H7J15 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 4) (s := 16) M11L60G6H7J16 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 3) (s := 17) M11L60G6H7J17 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 2) (s := 18) M11L60G6H7J18 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 1) (s := 19) M11L60G6H7J19 (rangeStep (f := (check10ForLg1g9g2 11 60 6 7)) (n := 0) (s := 20) M11L60G6H7J20 (rangeEnd (check10ForLg1g9g2 11 60 6 7) 21))))))))))))))))))))
theorem M11L60G6H7_half : (if 6 < 7 then check10ForLg1g9 11 60 6 7 else true) = true := by exact M11L60G6H7
private theorem M11L60G6H8J1 : (check10ForLg1g9g2 11 60 6 8) 1 = true := by decide +kernel
private theorem M11L60G6H8J2 : (check10ForLg1g9g2 11 60 6 8) 2 = true := by decide +kernel
private theorem M11L60G6H8J3 : (check10ForLg1g9g2 11 60 6 8) 3 = true := by decide +kernel
private theorem M11L60G6H8J4 : (check10ForLg1g9g2 11 60 6 8) 4 = true := by decide +kernel
private theorem M11L60G6H8J5 : (check10ForLg1g9g2 11 60 6 8) 5 = true := by decide +kernel
private theorem M11L60G6H8J6 : (check10ForLg1g9g2 11 60 6 8) 6 = true := by decide +kernel
private theorem M11L60G6H8J7 : (check10ForLg1g9g2 11 60 6 8) 7 = true := by decide +kernel
private theorem M11L60G6H8J8 : (check10ForLg1g9g2 11 60 6 8) 8 = true := by decide +kernel
private theorem M11L60G6H8J9 : (check10ForLg1g9g2 11 60 6 8) 9 = true := by decide +kernel
private theorem M11L60G6H8J10 : (check10ForLg1g9g2 11 60 6 8) 10 = true := by decide +kernel
private theorem M11L60G6H8J11 : (check10ForLg1g9g2 11 60 6 8) 11 = true := by decide +kernel
private theorem M11L60G6H8J12 : (check10ForLg1g9g2 11 60 6 8) 12 = true := by decide +kernel
private theorem M11L60G6H8J13 : (check10ForLg1g9g2 11 60 6 8) 13 = true := by decide +kernel
private theorem M11L60G6H8J14 : (check10ForLg1g9g2 11 60 6 8) 14 = true := by decide +kernel
private theorem M11L60G6H8J15 : (check10ForLg1g9g2 11 60 6 8) 15 = true := by decide +kernel
private theorem M11L60G6H8J16 : (check10ForLg1g9g2 11 60 6 8) 16 = true := by decide +kernel
private theorem M11L60G6H8J17 : (check10ForLg1g9g2 11 60 6 8) 17 = true := by decide +kernel
theorem M11L60G6H8 : check10ForLg1g9 11 60 6 8 = true := by
  change allRangeGo 17 1 (check10ForLg1g9g2 11 60 6 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 16) (s := 1) M11L60G6H8J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 15) (s := 2) M11L60G6H8J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 14) (s := 3) M11L60G6H8J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 13) (s := 4) M11L60G6H8J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 12) (s := 5) M11L60G6H8J5 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 11) (s := 6) M11L60G6H8J6 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 10) (s := 7) M11L60G6H8J7 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 9) (s := 8) M11L60G6H8J8 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 8) (s := 9) M11L60G6H8J9 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 7) (s := 10) M11L60G6H8J10 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 6) (s := 11) M11L60G6H8J11 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 5) (s := 12) M11L60G6H8J12 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 4) (s := 13) M11L60G6H8J13 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 3) (s := 14) M11L60G6H8J14 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 2) (s := 15) M11L60G6H8J15 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 1) (s := 16) M11L60G6H8J16 (rangeStep (f := (check10ForLg1g9g2 11 60 6 8)) (n := 0) (s := 17) M11L60G6H8J17 (rangeEnd (check10ForLg1g9g2 11 60 6 8) 18)))))))))))))))))
theorem M11L60G6H8_half : (if 6 < 8 then check10ForLg1g9 11 60 6 8 else true) = true := by exact M11L60G6H8
private theorem M11L60G6H9J1 : (check10ForLg1g9g2 11 60 6 9) 1 = true := by decide +kernel
private theorem M11L60G6H9J2 : (check10ForLg1g9g2 11 60 6 9) 2 = true := by decide +kernel
private theorem M11L60G6H9J3 : (check10ForLg1g9g2 11 60 6 9) 3 = true := by decide +kernel
private theorem M11L60G6H9J4 : (check10ForLg1g9g2 11 60 6 9) 4 = true := by decide +kernel
private theorem M11L60G6H9J5 : (check10ForLg1g9g2 11 60 6 9) 5 = true := by decide +kernel
private theorem M11L60G6H9J6 : (check10ForLg1g9g2 11 60 6 9) 6 = true := by decide +kernel
private theorem M11L60G6H9J7 : (check10ForLg1g9g2 11 60 6 9) 7 = true := by decide +kernel
private theorem M11L60G6H9J8 : (check10ForLg1g9g2 11 60 6 9) 8 = true := by decide +kernel
private theorem M11L60G6H9J9 : (check10ForLg1g9g2 11 60 6 9) 9 = true := by decide +kernel
private theorem M11L60G6H9J10 : (check10ForLg1g9g2 11 60 6 9) 10 = true := by decide +kernel
private theorem M11L60G6H9J11 : (check10ForLg1g9g2 11 60 6 9) 11 = true := by decide +kernel
private theorem M11L60G6H9J12 : (check10ForLg1g9g2 11 60 6 9) 12 = true := by decide +kernel
private theorem M11L60G6H9J13 : (check10ForLg1g9g2 11 60 6 9) 13 = true := by decide +kernel
private theorem M11L60G6H9J14 : (check10ForLg1g9g2 11 60 6 9) 14 = true := by decide +kernel
theorem M11L60G6H9 : check10ForLg1g9 11 60 6 9 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 60 6 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 13) (s := 1) M11L60G6H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 12) (s := 2) M11L60G6H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 11) (s := 3) M11L60G6H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 10) (s := 4) M11L60G6H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 9) (s := 5) M11L60G6H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 8) (s := 6) M11L60G6H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 7) (s := 7) M11L60G6H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 6) (s := 8) M11L60G6H9J8 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 5) (s := 9) M11L60G6H9J9 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 4) (s := 10) M11L60G6H9J10 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 3) (s := 11) M11L60G6H9J11 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 2) (s := 12) M11L60G6H9J12 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 1) (s := 13) M11L60G6H9J13 (rangeStep (f := (check10ForLg1g9g2 11 60 6 9)) (n := 0) (s := 14) M11L60G6H9J14 (rangeEnd (check10ForLg1g9g2 11 60 6 9) 15))))))))))))))
theorem M11L60G6H9_half : (if 6 < 9 then check10ForLg1g9 11 60 6 9 else true) = true := by exact M11L60G6H9
private theorem M11L60G6H10J1 : (check10ForLg1g9g2 11 60 6 10) 1 = true := by decide +kernel
private theorem M11L60G6H10J2 : (check10ForLg1g9g2 11 60 6 10) 2 = true := by decide +kernel
private theorem M11L60G6H10J3 : (check10ForLg1g9g2 11 60 6 10) 3 = true := by decide +kernel
private theorem M11L60G6H10J4 : (check10ForLg1g9g2 11 60 6 10) 4 = true := by decide +kernel
private theorem M11L60G6H10J5 : (check10ForLg1g9g2 11 60 6 10) 5 = true := by decide +kernel
private theorem M11L60G6H10J6 : (check10ForLg1g9g2 11 60 6 10) 6 = true := by decide +kernel
private theorem M11L60G6H10J7 : (check10ForLg1g9g2 11 60 6 10) 7 = true := by decide +kernel
private theorem M11L60G6H10J8 : (check10ForLg1g9g2 11 60 6 10) 8 = true := by decide +kernel
private theorem M11L60G6H10J9 : (check10ForLg1g9g2 11 60 6 10) 9 = true := by decide +kernel
private theorem M11L60G6H10J10 : (check10ForLg1g9g2 11 60 6 10) 10 = true := by decide +kernel
private theorem M11L60G6H10J11 : (check10ForLg1g9g2 11 60 6 10) 11 = true := by decide +kernel
theorem M11L60G6H10 : check10ForLg1g9 11 60 6 10 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 60 6 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 10) (s := 1) M11L60G6H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 9) (s := 2) M11L60G6H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 8) (s := 3) M11L60G6H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 7) (s := 4) M11L60G6H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 6) (s := 5) M11L60G6H10J5 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 5) (s := 6) M11L60G6H10J6 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 4) (s := 7) M11L60G6H10J7 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 3) (s := 8) M11L60G6H10J8 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 2) (s := 9) M11L60G6H10J9 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 1) (s := 10) M11L60G6H10J10 (rangeStep (f := (check10ForLg1g9g2 11 60 6 10)) (n := 0) (s := 11) M11L60G6H10J11 (rangeEnd (check10ForLg1g9g2 11 60 6 10) 12)))))))))))
theorem M11L60G6H10_half : (if 6 < 10 then check10ForLg1g9 11 60 6 10 else true) = true := by exact M11L60G6H10
private theorem M11L60G6H11J1 : (check10ForLg1g9g2 11 60 6 11) 1 = true := by decide +kernel
private theorem M11L60G6H11J2 : (check10ForLg1g9g2 11 60 6 11) 2 = true := by decide +kernel
private theorem M11L60G6H11J3 : (check10ForLg1g9g2 11 60 6 11) 3 = true := by decide +kernel
private theorem M11L60G6H11J4 : (check10ForLg1g9g2 11 60 6 11) 4 = true := by decide +kernel
private theorem M11L60G6H11J5 : (check10ForLg1g9g2 11 60 6 11) 5 = true := by decide +kernel
private theorem M11L60G6H11J6 : (check10ForLg1g9g2 11 60 6 11) 6 = true := by decide +kernel
private theorem M11L60G6H11J7 : (check10ForLg1g9g2 11 60 6 11) 7 = true := by decide +kernel
private theorem M11L60G6H11J8 : (check10ForLg1g9g2 11 60 6 11) 8 = true := by decide +kernel
theorem M11L60G6H11 : check10ForLg1g9 11 60 6 11 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 6 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 7) (s := 1) M11L60G6H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 6) (s := 2) M11L60G6H11J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 5) (s := 3) M11L60G6H11J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 4) (s := 4) M11L60G6H11J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 3) (s := 5) M11L60G6H11J5 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 2) (s := 6) M11L60G6H11J6 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 1) (s := 7) M11L60G6H11J7 (rangeStep (f := (check10ForLg1g9g2 11 60 6 11)) (n := 0) (s := 8) M11L60G6H11J8 (rangeEnd (check10ForLg1g9g2 11 60 6 11) 9))))))))
theorem M11L60G6H11_half : (if 6 < 11 then check10ForLg1g9 11 60 6 11 else true) = true := by exact M11L60G6H11
private theorem M11L60G6H12J1 : (check10ForLg1g9g2 11 60 6 12) 1 = true := by decide +kernel
private theorem M11L60G6H12J2 : (check10ForLg1g9g2 11 60 6 12) 2 = true := by decide +kernel
private theorem M11L60G6H12J3 : (check10ForLg1g9g2 11 60 6 12) 3 = true := by decide +kernel
private theorem M11L60G6H12J4 : (check10ForLg1g9g2 11 60 6 12) 4 = true := by decide +kernel
private theorem M11L60G6H12J5 : (check10ForLg1g9g2 11 60 6 12) 5 = true := by decide +kernel
theorem M11L60G6H12 : check10ForLg1g9 11 60 6 12 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 6 12) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 12)) (n := 4) (s := 1) M11L60G6H12J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 12)) (n := 3) (s := 2) M11L60G6H12J2 (rangeStep (f := (check10ForLg1g9g2 11 60 6 12)) (n := 2) (s := 3) M11L60G6H12J3 (rangeStep (f := (check10ForLg1g9g2 11 60 6 12)) (n := 1) (s := 4) M11L60G6H12J4 (rangeStep (f := (check10ForLg1g9g2 11 60 6 12)) (n := 0) (s := 5) M11L60G6H12J5 (rangeEnd (check10ForLg1g9g2 11 60 6 12) 6)))))
theorem M11L60G6H12_half : (if 6 < 12 then check10ForLg1g9 11 60 6 12 else true) = true := by exact M11L60G6H12
private theorem M11L60G6H13J1 : (check10ForLg1g9g2 11 60 6 13) 1 = true := by decide +kernel
private theorem M11L60G6H13J2 : (check10ForLg1g9g2 11 60 6 13) 2 = true := by decide +kernel
theorem M11L60G6H13 : check10ForLg1g9 11 60 6 13 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 6 13) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 6 13)) (n := 1) (s := 1) M11L60G6H13J1 (rangeStep (f := (check10ForLg1g9g2 11 60 6 13)) (n := 0) (s := 2) M11L60G6H13J2 (rangeEnd (check10ForLg1g9g2 11 60 6 13) 3))
theorem M11L60G6H13_half : (if 6 < 13 then check10ForLg1g9 11 60 6 13 else true) = true := by exact M11L60G6H13
theorem M11L60G6_ok : allRange 1 13 (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true) = true := by
  change allRangeGo 13 1 (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 12) (s := 1) M11L60G6H1_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 11) (s := 2) M11L60G6H2_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 10) (s := 3) M11L60G6H3_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 9) (s := 4) M11L60G6H4_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 8) (s := 5) M11L60G6H5_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 7) (s := 6) M11L60G6H6_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 6) (s := 7) M11L60G6H7_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 5) (s := 8) M11L60G6H8_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 4) (s := 9) M11L60G6H9_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 3) (s := 10) M11L60G6H10_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 2) (s := 11) M11L60G6H11_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 1) (s := 12) M11L60G6H12_half (rangeStep (f := (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true)) (n := 0) (s := 13) M11L60G6H13_half (rangeEnd (fun g9 => if 6 < g9 then check10ForLg1g9 11 60 6 g9 else true) 14)))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G7H1_half : (if 7 < 1 then check10ForLg1g9 11 60 7 1 else true) = true := by rfl
theorem M11L60G7H2_half : (if 7 < 2 then check10ForLg1g9 11 60 7 2 else true) = true := by rfl
theorem M11L60G7H3_half : (if 7 < 3 then check10ForLg1g9 11 60 7 3 else true) = true := by rfl
theorem M11L60G7H4_half : (if 7 < 4 then check10ForLg1g9 11 60 7 4 else true) = true := by rfl
theorem M11L60G7H5_half : (if 7 < 5 then check10ForLg1g9 11 60 7 5 else true) = true := by rfl
theorem M11L60G7H6_half : (if 7 < 6 then check10ForLg1g9 11 60 7 6 else true) = true := by rfl
theorem M11L60G7H7_half : (if 7 < 7 then check10ForLg1g9 11 60 7 7 else true) = true := by rfl
private theorem M11L60G7H8J1 : (check10ForLg1g9g2 11 60 7 8) 1 = true := by decide +kernel
private theorem M11L60G7H8J2 : (check10ForLg1g9g2 11 60 7 8) 2 = true := by decide +kernel
private theorem M11L60G7H8J3 : (check10ForLg1g9g2 11 60 7 8) 3 = true := by decide +kernel
private theorem M11L60G7H8J4 : (check10ForLg1g9g2 11 60 7 8) 4 = true := by decide +kernel
private theorem M11L60G7H8J5 : (check10ForLg1g9g2 11 60 7 8) 5 = true := by decide +kernel
private theorem M11L60G7H8J6 : (check10ForLg1g9g2 11 60 7 8) 6 = true := by decide +kernel
private theorem M11L60G7H8J7 : (check10ForLg1g9g2 11 60 7 8) 7 = true := by decide +kernel
private theorem M11L60G7H8J8 : (check10ForLg1g9g2 11 60 7 8) 8 = true := by decide +kernel
private theorem M11L60G7H8J9 : (check10ForLg1g9g2 11 60 7 8) 9 = true := by decide +kernel
private theorem M11L60G7H8J10 : (check10ForLg1g9g2 11 60 7 8) 10 = true := by decide +kernel
private theorem M11L60G7H8J11 : (check10ForLg1g9g2 11 60 7 8) 11 = true := by decide +kernel
private theorem M11L60G7H8J12 : (check10ForLg1g9g2 11 60 7 8) 12 = true := by decide +kernel
private theorem M11L60G7H8J13 : (check10ForLg1g9g2 11 60 7 8) 13 = true := by decide +kernel
private theorem M11L60G7H8J14 : (check10ForLg1g9g2 11 60 7 8) 14 = true := by decide +kernel
theorem M11L60G7H8 : check10ForLg1g9 11 60 7 8 = true := by
  change allRangeGo 14 1 (check10ForLg1g9g2 11 60 7 8) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 13) (s := 1) M11L60G7H8J1 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 12) (s := 2) M11L60G7H8J2 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 11) (s := 3) M11L60G7H8J3 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 10) (s := 4) M11L60G7H8J4 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 9) (s := 5) M11L60G7H8J5 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 8) (s := 6) M11L60G7H8J6 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 7) (s := 7) M11L60G7H8J7 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 6) (s := 8) M11L60G7H8J8 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 5) (s := 9) M11L60G7H8J9 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 4) (s := 10) M11L60G7H8J10 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 3) (s := 11) M11L60G7H8J11 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 2) (s := 12) M11L60G7H8J12 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 1) (s := 13) M11L60G7H8J13 (rangeStep (f := (check10ForLg1g9g2 11 60 7 8)) (n := 0) (s := 14) M11L60G7H8J14 (rangeEnd (check10ForLg1g9g2 11 60 7 8) 15))))))))))))))
theorem M11L60G7H8_half : (if 7 < 8 then check10ForLg1g9 11 60 7 8 else true) = true := by exact M11L60G7H8
private theorem M11L60G7H9J1 : (check10ForLg1g9g2 11 60 7 9) 1 = true := by decide +kernel
private theorem M11L60G7H9J2 : (check10ForLg1g9g2 11 60 7 9) 2 = true := by decide +kernel
private theorem M11L60G7H9J3 : (check10ForLg1g9g2 11 60 7 9) 3 = true := by decide +kernel
private theorem M11L60G7H9J4 : (check10ForLg1g9g2 11 60 7 9) 4 = true := by decide +kernel
private theorem M11L60G7H9J5 : (check10ForLg1g9g2 11 60 7 9) 5 = true := by decide +kernel
private theorem M11L60G7H9J6 : (check10ForLg1g9g2 11 60 7 9) 6 = true := by decide +kernel
private theorem M11L60G7H9J7 : (check10ForLg1g9g2 11 60 7 9) 7 = true := by decide +kernel
private theorem M11L60G7H9J8 : (check10ForLg1g9g2 11 60 7 9) 8 = true := by decide +kernel
private theorem M11L60G7H9J9 : (check10ForLg1g9g2 11 60 7 9) 9 = true := by decide +kernel
private theorem M11L60G7H9J10 : (check10ForLg1g9g2 11 60 7 9) 10 = true := by decide +kernel
private theorem M11L60G7H9J11 : (check10ForLg1g9g2 11 60 7 9) 11 = true := by decide +kernel
theorem M11L60G7H9 : check10ForLg1g9 11 60 7 9 = true := by
  change allRangeGo 11 1 (check10ForLg1g9g2 11 60 7 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 10) (s := 1) M11L60G7H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 9) (s := 2) M11L60G7H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 8) (s := 3) M11L60G7H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 7) (s := 4) M11L60G7H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 6) (s := 5) M11L60G7H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 5) (s := 6) M11L60G7H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 4) (s := 7) M11L60G7H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 3) (s := 8) M11L60G7H9J8 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 2) (s := 9) M11L60G7H9J9 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 1) (s := 10) M11L60G7H9J10 (rangeStep (f := (check10ForLg1g9g2 11 60 7 9)) (n := 0) (s := 11) M11L60G7H9J11 (rangeEnd (check10ForLg1g9g2 11 60 7 9) 12)))))))))))
theorem M11L60G7H9_half : (if 7 < 9 then check10ForLg1g9 11 60 7 9 else true) = true := by exact M11L60G7H9
private theorem M11L60G7H10J1 : (check10ForLg1g9g2 11 60 7 10) 1 = true := by decide +kernel
private theorem M11L60G7H10J2 : (check10ForLg1g9g2 11 60 7 10) 2 = true := by decide +kernel
private theorem M11L60G7H10J3 : (check10ForLg1g9g2 11 60 7 10) 3 = true := by decide +kernel
private theorem M11L60G7H10J4 : (check10ForLg1g9g2 11 60 7 10) 4 = true := by decide +kernel
private theorem M11L60G7H10J5 : (check10ForLg1g9g2 11 60 7 10) 5 = true := by decide +kernel
private theorem M11L60G7H10J6 : (check10ForLg1g9g2 11 60 7 10) 6 = true := by decide +kernel
private theorem M11L60G7H10J7 : (check10ForLg1g9g2 11 60 7 10) 7 = true := by decide +kernel
private theorem M11L60G7H10J8 : (check10ForLg1g9g2 11 60 7 10) 8 = true := by decide +kernel
theorem M11L60G7H10 : check10ForLg1g9 11 60 7 10 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 7 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 7) (s := 1) M11L60G7H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 6) (s := 2) M11L60G7H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 5) (s := 3) M11L60G7H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 4) (s := 4) M11L60G7H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 3) (s := 5) M11L60G7H10J5 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 2) (s := 6) M11L60G7H10J6 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 1) (s := 7) M11L60G7H10J7 (rangeStep (f := (check10ForLg1g9g2 11 60 7 10)) (n := 0) (s := 8) M11L60G7H10J8 (rangeEnd (check10ForLg1g9g2 11 60 7 10) 9))))))))
theorem M11L60G7H10_half : (if 7 < 10 then check10ForLg1g9 11 60 7 10 else true) = true := by exact M11L60G7H10
private theorem M11L60G7H11J1 : (check10ForLg1g9g2 11 60 7 11) 1 = true := by decide +kernel
private theorem M11L60G7H11J2 : (check10ForLg1g9g2 11 60 7 11) 2 = true := by decide +kernel
private theorem M11L60G7H11J3 : (check10ForLg1g9g2 11 60 7 11) 3 = true := by decide +kernel
private theorem M11L60G7H11J4 : (check10ForLg1g9g2 11 60 7 11) 4 = true := by decide +kernel
private theorem M11L60G7H11J5 : (check10ForLg1g9g2 11 60 7 11) 5 = true := by decide +kernel
theorem M11L60G7H11 : check10ForLg1g9 11 60 7 11 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 7 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 7 11)) (n := 4) (s := 1) M11L60G7H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 7 11)) (n := 3) (s := 2) M11L60G7H11J2 (rangeStep (f := (check10ForLg1g9g2 11 60 7 11)) (n := 2) (s := 3) M11L60G7H11J3 (rangeStep (f := (check10ForLg1g9g2 11 60 7 11)) (n := 1) (s := 4) M11L60G7H11J4 (rangeStep (f := (check10ForLg1g9g2 11 60 7 11)) (n := 0) (s := 5) M11L60G7H11J5 (rangeEnd (check10ForLg1g9g2 11 60 7 11) 6)))))
theorem M11L60G7H11_half : (if 7 < 11 then check10ForLg1g9 11 60 7 11 else true) = true := by exact M11L60G7H11
private theorem M11L60G7H12J1 : (check10ForLg1g9g2 11 60 7 12) 1 = true := by decide +kernel
private theorem M11L60G7H12J2 : (check10ForLg1g9g2 11 60 7 12) 2 = true := by decide +kernel
theorem M11L60G7H12 : check10ForLg1g9 11 60 7 12 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 7 12) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 7 12)) (n := 1) (s := 1) M11L60G7H12J1 (rangeStep (f := (check10ForLg1g9g2 11 60 7 12)) (n := 0) (s := 2) M11L60G7H12J2 (rangeEnd (check10ForLg1g9g2 11 60 7 12) 3))
theorem M11L60G7H12_half : (if 7 < 12 then check10ForLg1g9 11 60 7 12 else true) = true := by exact M11L60G7H12
theorem M11L60G7_ok : allRange 1 12 (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true) = true := by
  change allRangeGo 12 1 (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 11) (s := 1) M11L60G7H1_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 10) (s := 2) M11L60G7H2_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 9) (s := 3) M11L60G7H3_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 8) (s := 4) M11L60G7H4_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 7) (s := 5) M11L60G7H5_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 6) (s := 6) M11L60G7H6_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 5) (s := 7) M11L60G7H7_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 4) (s := 8) M11L60G7H8_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 3) (s := 9) M11L60G7H9_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 2) (s := 10) M11L60G7H10_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 1) (s := 11) M11L60G7H11_half (rangeStep (f := (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true)) (n := 0) (s := 12) M11L60G7H12_half (rangeEnd (fun g9 => if 7 < g9 then check10ForLg1g9 11 60 7 g9 else true) 13))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G8H1_half : (if 8 < 1 then check10ForLg1g9 11 60 8 1 else true) = true := by rfl
theorem M11L60G8H2_half : (if 8 < 2 then check10ForLg1g9 11 60 8 2 else true) = true := by rfl
theorem M11L60G8H3_half : (if 8 < 3 then check10ForLg1g9 11 60 8 3 else true) = true := by rfl
theorem M11L60G8H4_half : (if 8 < 4 then check10ForLg1g9 11 60 8 4 else true) = true := by rfl
theorem M11L60G8H5_half : (if 8 < 5 then check10ForLg1g9 11 60 8 5 else true) = true := by rfl
theorem M11L60G8H6_half : (if 8 < 6 then check10ForLg1g9 11 60 8 6 else true) = true := by rfl
theorem M11L60G8H7_half : (if 8 < 7 then check10ForLg1g9 11 60 8 7 else true) = true := by rfl
theorem M11L60G8H8_half : (if 8 < 8 then check10ForLg1g9 11 60 8 8 else true) = true := by rfl
private theorem M11L60G8H9J1 : (check10ForLg1g9g2 11 60 8 9) 1 = true := by decide +kernel
private theorem M11L60G8H9J2 : (check10ForLg1g9g2 11 60 8 9) 2 = true := by decide +kernel
private theorem M11L60G8H9J3 : (check10ForLg1g9g2 11 60 8 9) 3 = true := by decide +kernel
private theorem M11L60G8H9J4 : (check10ForLg1g9g2 11 60 8 9) 4 = true := by decide +kernel
private theorem M11L60G8H9J5 : (check10ForLg1g9g2 11 60 8 9) 5 = true := by decide +kernel
private theorem M11L60G8H9J6 : (check10ForLg1g9g2 11 60 8 9) 6 = true := by decide +kernel
private theorem M11L60G8H9J7 : (check10ForLg1g9g2 11 60 8 9) 7 = true := by decide +kernel
private theorem M11L60G8H9J8 : (check10ForLg1g9g2 11 60 8 9) 8 = true := by decide +kernel
theorem M11L60G8H9 : check10ForLg1g9 11 60 8 9 = true := by
  change allRangeGo 8 1 (check10ForLg1g9g2 11 60 8 9) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 7) (s := 1) M11L60G8H9J1 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 6) (s := 2) M11L60G8H9J2 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 5) (s := 3) M11L60G8H9J3 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 4) (s := 4) M11L60G8H9J4 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 3) (s := 5) M11L60G8H9J5 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 2) (s := 6) M11L60G8H9J6 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 1) (s := 7) M11L60G8H9J7 (rangeStep (f := (check10ForLg1g9g2 11 60 8 9)) (n := 0) (s := 8) M11L60G8H9J8 (rangeEnd (check10ForLg1g9g2 11 60 8 9) 9))))))))
theorem M11L60G8H9_half : (if 8 < 9 then check10ForLg1g9 11 60 8 9 else true) = true := by exact M11L60G8H9
private theorem M11L60G8H10J1 : (check10ForLg1g9g2 11 60 8 10) 1 = true := by decide +kernel
private theorem M11L60G8H10J2 : (check10ForLg1g9g2 11 60 8 10) 2 = true := by decide +kernel
private theorem M11L60G8H10J3 : (check10ForLg1g9g2 11 60 8 10) 3 = true := by decide +kernel
private theorem M11L60G8H10J4 : (check10ForLg1g9g2 11 60 8 10) 4 = true := by decide +kernel
private theorem M11L60G8H10J5 : (check10ForLg1g9g2 11 60 8 10) 5 = true := by decide +kernel
theorem M11L60G8H10 : check10ForLg1g9 11 60 8 10 = true := by
  change allRangeGo 5 1 (check10ForLg1g9g2 11 60 8 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 8 10)) (n := 4) (s := 1) M11L60G8H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 8 10)) (n := 3) (s := 2) M11L60G8H10J2 (rangeStep (f := (check10ForLg1g9g2 11 60 8 10)) (n := 2) (s := 3) M11L60G8H10J3 (rangeStep (f := (check10ForLg1g9g2 11 60 8 10)) (n := 1) (s := 4) M11L60G8H10J4 (rangeStep (f := (check10ForLg1g9g2 11 60 8 10)) (n := 0) (s := 5) M11L60G8H10J5 (rangeEnd (check10ForLg1g9g2 11 60 8 10) 6)))))
theorem M11L60G8H10_half : (if 8 < 10 then check10ForLg1g9 11 60 8 10 else true) = true := by exact M11L60G8H10
private theorem M11L60G8H11J1 : (check10ForLg1g9g2 11 60 8 11) 1 = true := by decide +kernel
private theorem M11L60G8H11J2 : (check10ForLg1g9g2 11 60 8 11) 2 = true := by decide +kernel
theorem M11L60G8H11 : check10ForLg1g9 11 60 8 11 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 8 11) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 8 11)) (n := 1) (s := 1) M11L60G8H11J1 (rangeStep (f := (check10ForLg1g9g2 11 60 8 11)) (n := 0) (s := 2) M11L60G8H11J2 (rangeEnd (check10ForLg1g9g2 11 60 8 11) 3))
theorem M11L60G8H11_half : (if 8 < 11 then check10ForLg1g9 11 60 8 11 else true) = true := by exact M11L60G8H11
theorem M11L60G8_ok : allRange 1 11 (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true) = true := by
  change allRangeGo 11 1 (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 10) (s := 1) M11L60G8H1_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 9) (s := 2) M11L60G8H2_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 8) (s := 3) M11L60G8H3_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 7) (s := 4) M11L60G8H4_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 6) (s := 5) M11L60G8H5_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 5) (s := 6) M11L60G8H6_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 4) (s := 7) M11L60G8H7_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 3) (s := 8) M11L60G8H8_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 2) (s := 9) M11L60G8H9_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 1) (s := 10) M11L60G8H10_half (rangeStep (f := (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true)) (n := 0) (s := 11) M11L60G8H11_half (rangeEnd (fun g9 => if 8 < g9 then check10ForLg1g9 11 60 8 g9 else true) 12)))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60G9H1_half : (if 9 < 1 then check10ForLg1g9 11 60 9 1 else true) = true := by rfl
theorem M11L60G9H2_half : (if 9 < 2 then check10ForLg1g9 11 60 9 2 else true) = true := by rfl
theorem M11L60G9H3_half : (if 9 < 3 then check10ForLg1g9 11 60 9 3 else true) = true := by rfl
theorem M11L60G9H4_half : (if 9 < 4 then check10ForLg1g9 11 60 9 4 else true) = true := by rfl
theorem M11L60G9H5_half : (if 9 < 5 then check10ForLg1g9 11 60 9 5 else true) = true := by rfl
theorem M11L60G9H6_half : (if 9 < 6 then check10ForLg1g9 11 60 9 6 else true) = true := by rfl
theorem M11L60G9H7_half : (if 9 < 7 then check10ForLg1g9 11 60 9 7 else true) = true := by rfl
theorem M11L60G9H8_half : (if 9 < 8 then check10ForLg1g9 11 60 9 8 else true) = true := by rfl
theorem M11L60G9H9_half : (if 9 < 9 then check10ForLg1g9 11 60 9 9 else true) = true := by rfl
private theorem M11L60G9H10J1 : (check10ForLg1g9g2 11 60 9 10) 1 = true := by decide +kernel
private theorem M11L60G9H10J2 : (check10ForLg1g9g2 11 60 9 10) 2 = true := by decide +kernel
theorem M11L60G9H10 : check10ForLg1g9 11 60 9 10 = true := by
  change allRangeGo 2 1 (check10ForLg1g9g2 11 60 9 10) = true
  exact rangeStep (f := (check10ForLg1g9g2 11 60 9 10)) (n := 1) (s := 1) M11L60G9H10J1 (rangeStep (f := (check10ForLg1g9g2 11 60 9 10)) (n := 0) (s := 2) M11L60G9H10J2 (rangeEnd (check10ForLg1g9g2 11 60 9 10) 3))
theorem M11L60G9H10_half : (if 9 < 10 then check10ForLg1g9 11 60 9 10 else true) = true := by exact M11L60G9H10
theorem M11L60G9_ok : allRange 1 10 (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true) = true := by
  change allRangeGo 10 1 (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true) = true
  exact rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 9) (s := 1) M11L60G9H1_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 8) (s := 2) M11L60G9H2_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 7) (s := 3) M11L60G9H3_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 6) (s := 4) M11L60G9H4_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 5) (s := 5) M11L60G9H5_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 4) (s := 6) M11L60G9H6_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 3) (s := 7) M11L60G9H7_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 2) (s := 8) M11L60G9H8_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 1) (s := 9) M11L60G9H9_half (rangeStep (f := (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true)) (n := 0) (s := 10) M11L60G9H10_half (rangeEnd (fun g9 => if 9 < g9 then check10ForLg1g9 11 60 9 g9 else true) 11))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L52_ok : checkPair 0 52 = true := by
  change allRangeGo 2 1 (fun g1 => allRange 1 (2 * 52 - 101 - g1) (check10ForLg1g9 0 52 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 52 - 101 - g1) (check10ForLg1g9 0 52 g1))) (n := 1) (s := 1) M0L52G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 52 - 101 - g1) (check10ForLg1g9 0 52 g1))) (n := 0) (s := 2) M0L52G2_ok (rangeEnd (fun g1 => allRange 1 (2 * 52 - 101 - g1) (check10ForLg1g9 0 52 g1)) 3))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L53_ok : checkPair 0 53 = true := by
  change allRangeGo 4 1 (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1))) (n := 3) (s := 1) M0L53G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1))) (n := 2) (s := 2) M0L53G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1))) (n := 1) (s := 3) M0L53G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1))) (n := 0) (s := 4) M0L53G4_ok (rangeEnd (fun g1 => allRange 1 (2 * 53 - 101 - g1) (check10ForLg1g9 0 53 g1)) 5))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M0L54_ok : checkPair 0 54 = true := by
  change allRangeGo 6 1 (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 5) (s := 1) M0L54G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 4) (s := 2) M0L54G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 3) (s := 3) M0L54G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 2) (s := 4) M0L54G4_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 1) (s := 5) M0L54G5_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1))) (n := 0) (s := 6) M0L54G6_ok (rangeEnd (fun g1 => allRange 1 (2 * 54 - 101 - g1) (check10ForLg1g9 0 54 g1)) 7))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L55_ok : checkPair 11 55 = true := by
  change allRangeGo 8 1 (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 7) (s := 1) M11L55G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 6) (s := 2) M11L55G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 5) (s := 3) M11L55G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 4) (s := 4) M11L55G4_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 3) (s := 5) M11L55G5_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 2) (s := 6) M11L55G6_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 1) (s := 7) M11L55G7_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1))) (n := 0) (s := 8) M11L55G8_ok (rangeEnd (fun g1 => allRange 1 (2 * 55 - 101 - g1) (check10ForLg1g9 11 55 g1)) 9))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L56_ok : checkPair 11 56 = true := by
  change allRangeGo 10 1 (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 9) (s := 1) M11L56G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 8) (s := 2) M11L56G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 7) (s := 3) M11L56G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 6) (s := 4) M11L56G4_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 5) (s := 5) M11L56G5_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 4) (s := 6) M11L56G6_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 3) (s := 7) M11L56G7_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 2) (s := 8) M11L56G8_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 1) (s := 9) M11L56G9_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1))) (n := 0) (s := 10) M11L56G10_ok (rangeEnd (fun g1 => allRange 1 (2 * 56 - 101 - g1) (check10ForLg1g9 11 56 g1)) 11))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L57_ok : checkPair 11 57 = true := by
  change allRangeGo 12 1 (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 11) (s := 1) M11L57G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 10) (s := 2) M11L57G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 9) (s := 3) M11L57G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 8) (s := 4) M11L57G4_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 7) (s := 5) M11L57G5_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 6) (s := 6) M11L57G6_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 5) (s := 7) M11L57G7_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 4) (s := 8) M11L57G8_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 3) (s := 9) M11L57G9_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 2) (s := 10) M11L57G10_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 1) (s := 11) M11L57G11_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1))) (n := 0) (s := 12) M11L57G12_ok (rangeEnd (fun g1 => allRange 1 (2 * 57 - 101 - g1) (check10ForLg1g9 11 57 g1)) 13))))))))))))
end DisjointGolombRulersRefutation
end

section
open DisjointGolombRulersRefutation.Core
namespace DisjointGolombRulersRefutation
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem M11L60_ok : checkPairHalf 11 60 = true := by
  change allRangeGo 18 1 (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true)) = true
  exact rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 17) (s := 1) M11L60G1_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 16) (s := 2) M11L60G2_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 15) (s := 3) M11L60G3_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 14) (s := 4) M11L60G4_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 13) (s := 5) M11L60G5_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 12) (s := 6) M11L60G6_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 11) (s := 7) M11L60G7_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 10) (s := 8) M11L60G8_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 9) (s := 9) M11L60G9_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 8) (s := 10) M11L60G10_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 7) (s := 11) M11L60G11_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 6) (s := 12) M11L60G12_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 5) (s := 13) M11L60G13_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 4) (s := 14) M11L60G14_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 3) (s := 15) M11L60G15_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 2) (s := 16) M11L60G16_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 1) (s := 17) M11L60G17_ok (rangeStep (f := (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true))) (n := 0) (s := 18) M11L60G18_ok (rangeEnd (fun g1 => allRange 1 (2 * 60 - 101 - g1) (fun g9 => if g1 < g9 then check10ForLg1g9 11 60 g1 g9 else true)) 19))))))))))))))))))
end DisjointGolombRulersRefutation
end

section
namespace DisjointGolombRulersRefutation
open Finset

theorem witness57_no_ten : ¬ HasDGRIn 1 10 witness57 :=
  not_hasDGRIn_witness57_half M0L52_ok M0L53_ok M0L54_ok M11L55_ok M11L56_ok M11L57_ok M11L60_ok

/-- If N has the universal 10-mark property, it is at least 58.
This gives the stronger lower bound on Y(1,10), without assuming its existence. -/
theorem universal_golomb_ten_ge58 (N : ℕ)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn 1 10 A) :
    58 ≤ N := by
  by_contra hn
  have hN : N ≤ witness57.card := by rw [witness57_card]; omega
  obtain ⟨A,hsub,hcard⟩ := exists_subset_card_eq hN
  apply witness57_no_ten
  exact hasDGRIn_mono hsub (h A hcard (fun a ha => (witness57_mem (hsub ha)).1))

#print axioms witness57_no_ten
#print axioms universal_golomb_ten_ge58
theorem packing_floor (bad : ¬ HasDGRIn 1 10 witness57)
    {I J N : ℕ} (hi : 0 < I) (hj : 10 ≤ J)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn I J A) :
    57 + I * (J - 9) ≤ N := by
  let T := Icc 62 (N+4)
  have ht : T.card = N-57 := by unfold T; rw [Nat.card_Icc]; omega
  have hd : Disjoint witness57 T := by
    apply disjoint_left.mpr
    intro x hx hy
    have := (witness57_mem hx).2.1
    have := (mem_Icc.mp hy).1
    omega
  have hn : N ≤ (witness57 ∪ T).card := by
    rw [card_union_of_disjoint hd, witness57_card, ht]
    omega
  obtain ⟨A,ha,hN⟩ := exists_subset_card_eq hn
  obtain ⟨R,hR,hr,hdis⟩ := h A hN (by
    intro x hx
    rcases mem_union.mp (ha hx) with hw|hw
    · exact (witness57_mem hw).1
    · have := (mem_Icc.mp hw).1
      omega)
  have per (r) (hm : r ∈ R) : J-9 ≤ (r \ witness57).card := by
    have small : (r ∩ witness57).card < 10 := by
      by_contra! hbig
      obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hbig
      apply bad
      refine ⟨{s}, by simp, ?_, ?_⟩
      · simp only [mem_singleton, forall_eq]
        have sub : s ⊆ r := hs.trans inter_subset_left
        refine ⟨hs.trans inter_subset_right,hc,?_⟩
        intro a ha' b hb c hc' d hd' he
        exact (hr r hm).2.2 a (sub ha') b (sub hb) c (sub hc') d (sub hd') he
      · simp
    have := card_sdiff_add_card_inter r witness57
    have := (hr r hm).2.1
    omega
  have sub : (R.biUnion fun r => r \ witness57) ⊆ T := by
    intro x hx
    obtain ⟨r,hm,hx⟩ := mem_biUnion.mp hx
    exact (mem_union.mp (ha ((hr r hm).1 (mem_sdiff.mp hx).1))).resolve_left (mem_sdiff.mp hx).2
  have count := card_le_card sub
  rw [card_biUnion,ht] at count
  · have lower := (sum_le_sum per).trans count
    simp only [sum_const, hR] at lower
    change I * (J-9) ≤ N-57 at lower
    have hp : 0 < I*(J-9) := Nat.mul_pos hi (by omega)
    omega
  · intro r hr' s hs' hne
    exact (hdis r hr' s hs' hne).mono sdiff_subset sdiff_subset
#print axioms packing_floor
theorem universal_packing_floor {I J N : ℕ} (hi : 0 < I) (hj : 10 ≤ J)
    (h : ∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn I J A) :
    57 + I * (J - 9) ≤ N :=
  packing_floor witness57_no_ten hi hj h
#print axioms universal_packing_floor

end DisjointGolombRulersRefutation
end

open Finset
namespace DisjointGolombRulersRefutation

def ascending (S : Finset ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2

lemma asc_count (S : Finset ℕ) : 2*(ascending S).card + S.card ≤ S.card^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp [ascending]
  | insert x S hx ih =>
    have hn : x ∉ S := fun h => (hx _ h).false
    have sub : ascending (insert x S) ⊆ ascending S ∪ S.image (fun a => (a,x)) := by
      rintro ⟨a,b⟩ h
      simp only [ascending,mem_filter,mem_product,mem_insert,mem_union,mem_image] at *
      rcases h with ⟨⟨ha,hb⟩,hlt⟩
      rcases ha with rfl|ha
      · rcases hb with rfl|hb
        · omega
        · exact ((hx _ hb).asymm hlt).elim
      rcases hb with rfl|hb
      · exact Or.inr ⟨a,ha,rfl⟩
      exact Or.inl ⟨⟨ha,hb⟩,hlt⟩
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem hn]
    nlinarith

/-- Potential future collisions c+x=a+b with c<a≤b. -/
def forbidden (S : Finset ℕ) :=
  ((ascending S ×ˢ S).filter fun p => p.1.2 ≤ p.2).image
    fun p => p.1.2 + p.2 - p.1.1

lemma mem_forbid {S : Finset ℕ} {x : ℕ} :
    x ∈ forbidden S ↔ ∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S, c < a ∧ a ≤ b ∧ a+b-c=x := by
  simp only [forbidden,ascending,mem_image,Prod.exists,mem_filter,mem_product]
  constructor
  · rintro ⟨c,a,b,⟨⟨⟨⟨hc,ha⟩,hlt⟩,hb⟩,hle⟩,he⟩
    exact ⟨c,hc,a,ha,b,hb,hlt,hle,he⟩
  · rintro ⟨c,hc,a,ha,b,hb,hlt,hle,he⟩
    exact ⟨c,a,b,⟨⟨⟨⟨hc,ha⟩,hlt⟩,hb⟩,hle⟩,he⟩

lemma forbid_count (S : Finset ℕ) : 6*(forbidden S).card + S.card ≤ S.card^3 := by
  induction S using Finset.induction_on_max with
  | empty => simp [forbidden,ascending]
  | insert x S hx ih =>
    have hn : x ∉ S := fun h => (hx _ h).false
    have sub : forbidden (insert x S) ⊆ forbidden S ∪
        (ascending (insert x S)).image (fun p => p.2 + x - p.1) := by
      intro y hy
      obtain ⟨c,hc,a,ha,b,hb,hlt,hle,he⟩ := mem_forbid.mp hy
      rcases mem_insert.mp hb with rfl|hb'
      · exact mem_union_right _ (mem_image.mpr ⟨(c,a),mem_filter.mpr
          ⟨mem_product.mpr ⟨hc,ha⟩,hlt⟩,he⟩)
      have hbx := hx b hb'
      exact mem_union_left _ (mem_forbid.mpr ⟨c,(mem_insert.mp hc).resolve_left (by omega),
        a,(mem_insert.mp ha).resolve_left (by omega),b,hb',hlt,hle,he⟩)
    have h := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    have hp := asc_count (insert x S)
    rw [card_insert_of_notMem hn] at hp ⊢
    nlinarith

lemma safe_insert {S : Finset ℕ} {x : ℕ} (hx : ∀ y ∈ S, y < x)
    (h : IsSidon (S : Set ℕ)) (safe : x ∉ forbidden S) :
    IsSidon ((insert x S : Finset ℕ) : Set ℕ) := by
  have no (c a b : ℕ) (hc : c ∈ S) (ha : a ∈ S) (hb : b ∈ S) (he : x+c=a+b) : False := by
    have := hx a ha
    have := hx b hb
    apply safe
    apply mem_forbid.mpr
    rcases le_total a b with hab|hab
    · exact ⟨c,hc,a,ha,b,hb,by omega,hab,by omega⟩
    · exact ⟨c,hc,b,hb,a,ha,by omega,hab,by omega⟩
  intro a ha b hb c hc d hd he
  simp only [mem_coe,mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
  all_goals first
    | omega
    | exact h a ha b hb c hc d hd he
    | exfalso; apply no _ _ _ hc hb hd; omega
    | exfalso; apply no _ _ _ ha hb hd; omega
    | exfalso; apply no _ _ _ hb ha hc; omega
    | exfalso; apply no _ _ _ hd ha hc; omega
    | exfalso; have := hx _ hb; have := hx _ hd; omega
    | exfalso; have := hx _ ha; have := hx _ hc; omega

theorem greedy_cover (A : Finset ℕ) :
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ A ⊆ S ∪ forbidden S := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅,Subset.rfl,by simp [IsSidon],empty_subset _⟩
  | insert x A hx ih =>
    obtain ⟨S,hs,h,cover⟩ := ih
    by_cases hb : x ∈ forbidden S
    · exact ⟨S,hs.trans (subset_insert _ _),h,insert_subset (mem_union_right _ hb) cover⟩
    refine ⟨insert x S,insert_subset_insert x hs,safe_insert (fun _ hy => hx _ (hs hy)) h hb,?_⟩
    have mono : forbidden S ⊆ forbidden (insert x S) := by
      intro y hy
      obtain ⟨c,hc,a,ha,b,hb',ht,hl,he⟩ := mem_forbid.mp hy
      exact mem_forbid.mpr ⟨c,mem_insert_of_mem hc,a,mem_insert_of_mem ha,
        b,mem_insert_of_mem hb',ht,hl,he⟩
    exact insert_subset (mem_union_left _ (mem_insert_self _ _))
      (cover.trans (union_subset_union (subset_insert _ _) mono))

theorem greedy_size (A : Finset ℕ) (k : ℕ) (ha : k^3 + 5*k < 6*A.card) :
    ∃ S ⊆ A, S.card = k+1 ∧ IsSidon (S : Set ℕ) := by
  obtain ⟨S,hs,h,cover⟩ := greedy_cover A
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hsize : k+1 ≤ S.card := by
    by_contra! he
    have hp := Nat.pow_le_pow_left (show S.card ≤ k by omega) 3
    have := forbid_count S
    omega
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hsize
  exact ⟨T,ht.trans hs,he,fun a ha b hb c hc d hd => h a (ht ha) b (ht hb) c (ht hc) d (ht hd)⟩

theorem pack_step {k i : ℕ} {A S : Finset ℕ} (hs : S ⊆ A) (hc : S.card = k+1)
    (hg : IsSidon (S : Set ℕ)) (h : HasDGRIn i (k+1) (A \ S)) :
    HasDGRIn (i+1) (k+1) A := by
  obtain ⟨R,hr,hm,hd⟩ := h
  have dis (T) (ht : T ∈ R) : Disjoint S T := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((hm T ht).1 hy)).2 hx
  have hn : S ∉ R := by
    intro ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact disjoint_left.mp (dis _ ht) hx hx
  refine ⟨insert S R,by rw [card_insert_of_notMem hn,hr],?_,?_⟩
  · intro T ht
    rcases mem_insert.mp ht with rfl|hT
    · exact ⟨hs,hc,hg⟩
    exact ⟨(hm _ hT).1.trans sdiff_subset,(hm _ hT).2⟩
  · intro T ht U hu hne
    rcases mem_insert.mp ht with rfl|ht' <;> rcases mem_insert.mp hu with rfl|hu'
    · exact (hne rfl).elim
    · exact dis _ hu'
    · exact (dis _ ht').symm
    · exact hd _ ht' _ hu' hne

theorem greedy_pack (A : Finset ℕ) (i k : ℕ)
    (ha : k^3 + 5*k + 6*i*(k+1) < 6*A.card) : HasDGRIn (i+1) (k+1) A := by
  induction i generalizing A with
  | zero =>
    obtain ⟨S,hs,hc,hg⟩ := greedy_size A k (by omega)
    exact pack_step hs hc hg ⟨∅,by simp [IsDGRFamily]⟩
  | succ i ih =>
    obtain ⟨S,hs,hc,hg⟩ := greedy_size A k (by omega)
    apply pack_step hs hc hg
    apply ih
    rw [card_sdiff_of_subset hs,hc]
    have eq : 6*(i+1)*(k+1) = 6*i*(k+1) + 6*(k+1) := by ring
    omega

theorem pack_ten (A : Finset ℕ) (i : ℕ) (ha : 130 + 10*i ≤ A.card) :
    HasDGRIn (i+1) 10 A := greedy_pack A i 9 (by norm_num; omega)

#print axioms greedy_pack
#print axioms pack_ten
end DisjointGolombRulersRefutation

open Finset
namespace DisjointGolombRulersRefutation

/-- On adjoining x to an arbitrary Sidon set, every new collision either
uses x once or expresses it as a midpoint. -/
def exceptions (S : Finset ℕ) :=
  ((S ×ˢ S) ×ˢ S).image (fun p => p.1.1 + p.1.2 - p.2) ∪
    (S ×ˢ S).image (fun p => (p.1 + p.2)/2)

lemma exc_card (S : Finset ℕ) :
    (exceptions S).card ≤ S.card^3 + S.card^2 := by
  unfold exceptions
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp only [card_product]
  exact le_of_eq (by ring)

lemma adjoin {S : Finset ℕ} {x : ℕ} (h : IsSidon (S : Set ℕ))
    (hs : x ∉ exceptions S) : IsSidon ((insert x S : Finset ℕ) : Set ℕ) := by
  have no (a b c : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (he : a+b=x+c) : False := by
    apply hs
    exact mem_union_left _ (mem_image.mpr ⟨((a,b),c),mem_product.mpr
      ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,by dsimp; omega⟩)
  have mid (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) (he : a+b=x+x) : False := by
    apply hs
    exact mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by dsimp; omega⟩)
  intro a ha b hb c hc d hd he
  simp only [mem_coe,mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
  all_goals first
    | omega
    | exact h a ha b hb c hc d hd he
    | exfalso; apply no _ _ _ hb hd hc; omega
    | exfalso; apply no _ _ _ hb hd ha; omega
    | exfalso; apply no _ _ _ ha hc hb; omega
    | exfalso; apply no _ _ _ ha hc hd; omega
    | exfalso; apply mid _ _ hb hd; omega
    | exfalso; apply mid _ _ ha hc; omega

lemma rooted (S : Finset ℕ) (x k : ℕ) (hs : k^3+k^2 < S.card) :
    ∃ T ⊆ insert x S, x ∈ T ∧ T.card = k+1 ∧ IsSidon (T : Set ℕ) := by
  induction k with
  | zero => exact ⟨{x},by simp,by simp,by simp,by simp [IsSidon]⟩
  | succ k ih =>
    obtain ⟨T,ht,hx,hc,h⟩ := ih (by nlinarith)
    have he := exc_card T
    rw [hc] at he
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card (he.trans_lt hs)
    have hnt : y ∉ T := by
      intro hm
      apply hn
      exact mem_union_right _ (mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hm,hm⟩,by dsimp; omega⟩)
    exact ⟨insert y T,insert_subset (mem_insert_of_mem hy) ht,mem_insert_of_mem hx,
      by rw [card_insert_of_notMem hnt,hc],adjoin h hn⟩

lemma sidon_sub {S T : Finset ℕ} (ht : T ⊆ S) (h : IsSidon (S : Set ℕ)) :
    IsSidon (T : Set ℕ) :=
  fun a ha b hb c hc d hd => h a (ht ha) b (ht hb) c (ht hc) d (ht hd)

lemma sidon_pack (i k : ℕ) (A : Finset ℕ) (h : IsSidon (A : Set ℕ))
    (ha : i*(k+1) ≤ A.card) : HasDGRIn i (k+1) A := by
  induction i generalizing A with
  | zero => exact ⟨∅,by simp [IsDGRFamily]⟩
  | succ i ih =>
    rw [Nat.succ_mul] at ha
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show k+1 ≤ A.card by omega)
    apply pack_step hs hc (sidon_sub hs h)
    apply ih _ (sidon_sub sdiff_subset h)
    rw [card_sdiff_of_subset hs,hc]
    omega

/-- A bank S of Sidon marks can absorb all remaining points of A.
Each use consumes just k marks from S. -/
theorem absorb (k i : ℕ) (A S : Finset ℕ) (hs : S ⊆ A) (h : IsSidon (S : Set ℕ))
    (ha : i*(k+1) ≤ A.card)
    (hb : k^3+k^2 + k*(A \ S).card < S.card) : HasDGRIn i (k+1) A := by
  induction i generalizing A S with
  | zero => exact ⟨∅,by simp [IsDGRFamily]⟩
  | succ i ih =>
    by_cases hem : (A \ S).Nonempty
    · obtain ⟨x,hx⟩ := hem
      obtain ⟨T,ht,hm,hc,hg⟩ := rooted S x k (by omega)
      have tx : T ⊆ A := ht.trans (insert_subset (mem_sdiff.mp hx).1 hs)
      apply pack_step tx hc hg
      have sub : S \ T ⊆ A \ T := sdiff_subset_sdiff hs Subset.rfl
      apply ih _ _ sub (sidon_sub sdiff_subset h)
      · rw [Nat.succ_mul] at ha
        rw [card_sdiff_of_subset tx,hc]
        omega
      · have he : (A \ T) \ (S \ T) = (A \ S).erase x := by
          ext y
          simp only [mem_sdiff,mem_erase]
          constructor
          · rintro ⟨⟨hy,hy'⟩,hn⟩
            exact ⟨fun eq => hy' (eq ▸ hm),hy,fun hys => hn ⟨hys,hy'⟩⟩
          · rintro ⟨hy,hy',hn⟩
            exact ⟨⟨hy',fun hyt => hn ((mem_insert.mp (ht hyt)).resolve_left hy)⟩,
              fun ht' => hn ht'.1⟩
        have hi : S ∩ T = T.erase x := by
          ext y
          simp only [mem_inter,mem_erase]
          exact ⟨fun ⟨hy,hyt⟩ => ⟨fun eq => (mem_sdiff.mp hx).2 (eq ▸ hy),hyt⟩,
            fun ⟨hy,hyt⟩ => ⟨(mem_insert.mp (ht hyt)).resolve_left hy,hyt⟩⟩
        have hp := card_sdiff_add_card_inter S T
        rw [hi,card_erase_of_mem hm,hc] at hp
        have hd := card_pos.mpr (show (A \ S).Nonempty from ⟨x,hx⟩)
        rw [he,card_erase_of_mem hx,Nat.mul_sub,Nat.mul_one]
        have := Nat.mul_le_mul_left k hd
        simp only [Nat.mul_one] at this
        omega
    · have he : A ⊆ S := fun y hy => by
        by_contra hn
        exact hem ⟨y,mem_sdiff.mpr ⟨hy,hn⟩⟩
      exact sidon_pack _ _ _ (sidon_sub he h) ha

def bankSize (k : ℕ) := k^3+k^2 + k*((k^3+5*k)/6)

theorem with_bank (k i : ℕ) (A S : Finset ℕ) (hs : S ⊆ A) (h : IsSidon (S : Set ℕ))
    (ha : i*(k+1) ≤ A.card) (hb : bankSize k < S.card) : HasDGRIn i (k+1) A := by
  induction i generalizing A with
  | zero => exact ⟨∅,by simp [IsDGRFamily]⟩
  | succ i ih =>
    by_cases hl : k^3+5*k < 6*(A \ S).card
    · obtain ⟨T,ht,hc,hg⟩ := greedy_size _ k hl
      have tx := ht.trans sdiff_subset
      apply pack_step tx hc hg
      apply ih
      · intro y hy
        exact mem_sdiff.mpr ⟨hs hy,fun hyt => (mem_sdiff.mp (ht hyt)).2 hy⟩
      · rw [Nat.succ_mul] at ha
        rw [card_sdiff_of_subset tx,hc]
        omega
    · apply absorb k _ _ _ hs h ha
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega :
        (A \ S).card ≤ (k^3+5*k)/6)) _) hb

theorem eventual_perfect (A : Finset ℕ) (i k : ℕ)
    (ha : i*(k+1) ≤ A.card) (hb : (bankSize k)^3 + 5*bankSize k < 6*A.card) :
    HasDGRIn i (k+1) A := by
  obtain ⟨S,hs,hc,h⟩ := greedy_size _ _ hb
  exact with_bank k i A S hs h ha (by omega)
#print axioms eventual_perfect
end DisjointGolombRulersRefutation

open Finset
namespace DisjointGolombRulersRefutation
abbrev Family := Finset (Finset ℕ)
def supportOf (R : Family) := R.biUnion id

lemma support_card {n j A R} (h : IsDGRFamily n j A R) : (supportOf R).card = n*j := by
  unfold supportOf
  rw [card_biUnion (show (↑R : Set (Finset ℕ)).PairwiseDisjoint id from h.2.2)]
  calc
    _ = ∑ _ ∈ R, j := sum_congr rfl fun S hs => (h.2.1 S hs).2.1
    _ = n*j := by rw [sum_const,h.1]; rfl

lemma support_sub {n j A R} (h : IsDGRFamily n j A R) : supportOf R ⊆ A := by
  intro y hy
  obtain ⟨S,hs,hy⟩ := mem_biUnion.mp hy
  exact (h.2.1 S hs).1 hy

lemma narrow {n j A B R} (h : IsDGRFamily n j A R) (hs : supportOf R ⊆ B) :
    IsDGRFamily n j B R :=
  ⟨h.1,fun S hm => ⟨fun _ hy => hs (mem_biUnion.mpr ⟨S,hm,hy⟩),(h.2.1 S hm).2⟩,h.2.2⟩

lemma without {n j A R T} (h : IsDGRFamily (n+1) j A R) (ht : T ∈ R) :
    IsDGRFamily n j (A \ T) (R.erase T) := by
  refine ⟨by rw [card_erase_of_mem ht,h.1]; omega, ?_, ?_⟩
  · intro S hs
    obtain ⟨hn,hm⟩ := mem_erase.mp hs
    exact ⟨fun x hx => mem_sdiff.mpr ⟨(h.2.1 S hm).1 hx,
      disjoint_left.mp (h.2.2 S hm T ht hn) hx⟩,(h.2.1 S hm).2⟩
  · exact fun S hs U hu => h.2.2 S (mem_erase.mp hs).2 U (mem_erase.mp hu).2

lemma transport {i j A B} (h : HasDGRIn i j A) (hs : A ⊆ B) : HasDGRIn i j B := by
  obtain ⟨R,hr⟩ := h
  exact ⟨R,narrow hr ((support_sub hr).trans hs)⟩

def cost (R : Family) (D : Finset ℕ) := ∑ S ∈ R, (D ∩ exceptions S).card

/-- Strictly fewer forbidden pairs than rows guarantee a legal bijective extension.
When an obstruction exists, remove a row carrying at least one obstruction. -/
lemma extend_rows (n j : ℕ) (A D : Finset ℕ) (R : Family)
    (h : IsDGRFamily n j A R) (hd : D.card = n) (ha : Disjoint A D)
    (hc : n = 0 ∨ cost R D < n) :
    HasDGRIn n (j+1) (A ∪ D) := by
  induction n generalizing R A D with
  | zero => exact ⟨∅,by simp [IsDGRFamily]⟩
  | succ n ih =>
    have hlt := hc.resolve_left (by omega)
    obtain ⟨S,hs,hh⟩ : ∃ S ∈ R, cost R D = 0 ∨ 0 < (D ∩ exceptions S).card := by
      by_cases hz : cost R D = 0
      · obtain ⟨S,hs⟩ := card_pos.mp (show 0 < R.card by rw [h.1]; omega)
        exact ⟨S,hs,Or.inl hz⟩
      by_contra! hn
      apply hz
      apply sum_eq_zero
      intro S hs
      exact le_antisymm (hn S hs).2 (Nat.zero_le _)
    have he : cost R D = (D ∩ exceptions S).card + cost (R.erase S) D :=
      (add_sum_erase R (fun U => (D ∩ exceptions U).card) hs).symm
    obtain ⟨x,hx,hno⟩ := exists_mem_notMem_of_card_lt_card
      (show (D ∩ exceptions S).card < D.card by omega)
    have safe : x ∉ exceptions S := fun hm => hno (mem_inter.mpr ⟨hx,hm⟩)
    have sx := (h.2.1 S hs).1
    have hn : x ∉ A := fun hy => disjoint_left.mp ha hy hx
    have hcost : cost (R.erase S) (D.erase x) ≤ cost (R.erase S) D :=
      sum_le_sum fun U _ => card_le_card (inter_subset_inter (erase_subset _ _) Subset.rfl)
    have hr := ih (A \ S) (D.erase x) (R.erase S) (without h hs)
      (by rw [card_erase_of_mem hx,hd]; omega)
      (ha.mono sdiff_subset (erase_subset _ _)) (by omega)
    apply pack_step (S := insert x S) (insert_subset (mem_union_right _ hx)
      (sx.trans subset_union_left)) (by rw [card_insert_of_notMem (fun hm => hn (sx hm)),
        (h.2.1 S hs).2.1]) (adjoin (h.2.1 S hs).2.2 safe)
    apply transport hr
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨hm,hns⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨mem_union_left _ hm,fun he' =>
        (mem_insert.mp he').elim (fun hyx => hn (hyx ▸ hm)) hns⟩
    · obtain ⟨hne,hm⟩ := mem_erase.mp hy
      exact mem_sdiff.mpr ⟨mem_union_right _ hm,fun he' =>
        disjoint_left.mp ha (sx ((mem_insert.mp he').resolve_left hne)) hm⟩

def pairsLE (S : Finset ℕ) := ascending S ∪ S.image (fun a => (a,a))

lemma pairs_le (S : Finset ℕ) : 2*(pairsLE S).card ≤ S.card*(S.card+1) := by
  have hh := (card_union_le (ascending S) (S.image (fun a => (a,a)))).trans
    (Nat.add_le_add_left card_image_le _)
  unfold pairsLE
  nlinarith [asc_count S]

lemma pairs_mem {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (he : a ≤ b) :
    (a,b) ∈ pairsLE S := by
  rcases he.eq_or_lt with rfl|hl
  · exact mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hl⟩)

def risk (j : ℕ) := (j^3-j)/2

theorem risk_bound (S : Finset ℕ) : (exceptions S \ S).card ≤ risk S.card := by
  let F := fun c => (pairsLE (S.erase c)).image (fun p => p.1+p.2-c)
  let M := (ascending S).image (fun p => (p.1+p.2)/2)
  have sub : exceptions S \ S ⊆ S.biUnion F ∪ M := by
    intro y hy
    obtain ⟨he,hn⟩ := mem_sdiff.mp hy
    rcases mem_union.mp he with hh|hh
    · obtain ⟨⟨⟨a,b⟩,c⟩,hab,rfl⟩ := mem_image.mp hh
      obtain ⟨hab,hc⟩ := mem_product.mp hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change a+b-c ∉ S at hn
      have hac : a ∈ S.erase c := mem_erase.mpr ⟨by intro h; apply hn; rw [h,Nat.add_sub_cancel_left]; exact hb,ha⟩
      have hbc : b ∈ S.erase c := mem_erase.mpr ⟨by intro h; apply hn; rw [h,Nat.add_sub_cancel]; exact ha,hb⟩
      apply mem_union_left
      refine mem_biUnion.mpr ⟨c,hc,?_⟩
      rcases le_total a b with h|h
      · exact mem_image.mpr ⟨(a,b),pairs_mem hac hbc h,rfl⟩
      exact mem_image.mpr ⟨(b,a),pairs_mem hbc hac h,by dsimp; rw [add_comm]⟩
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hh
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change (a+b)/2 ∉ S at hn
      apply mem_union_right
      rcases lt_trichotomy a b with h|h|h
      · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h⟩,rfl⟩
      · exact (hn (by rw [show (a+b)/2 = a by omega]; exact ha)).elim
      exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,h⟩,by dsimp; rw [add_comm]⟩
  have hF (c) (hc : c ∈ S) : (F c).card ≤ (S.card*(S.card-1))/2 := by
    have h := pairs_le (S.erase c)
    have hp := card_pos.mpr (show S.Nonempty from ⟨c,hc⟩)
    rw [card_erase_of_mem hc, Nat.sub_add_cancel hp,mul_comm (S.card-1)] at h
    exact card_image_le.trans (by omega)
  have hh := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_biUnion_le_card_mul S F _ hF)
      (show M.card ≤ (ascending S).card from card_image_le)))
  have hmul := Nat.mul_le_mul_left S.card (show 2*(S.card*(S.card-1)/2) ≤ S.card*(S.card-1) by omega)
  have eq : S.card*(S.card*(S.card-1)) + S.card^2 = S.card^3 := by
    cases S.card with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one]; ring
  unfold risk
  have hu : 2*(exceptions S \ S).card + S.card ≤ S.card^3 := by
    nlinarith only [hmul,eq,hh,asc_count S]
  omega

lemma risk_mono {a b : ℕ} (h : a ≤ b) : risk a ≤ risk b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    apply ih.trans
    unfold risk
    have : b^3+1 ≤ (b+1)^3 := by nlinarith
    omega

lemma donor {n j m A B R Q} (h : IsDGRFamily n j A R)
    (hq : IsDGRFamily m n B Q) (hn : 0 < n) (hdAB : Disjoint A B) (hm : risk j < m) :
    ∃ D ∈ Q, cost R D < n := by
  by_contra! bad
  have hl : m*n ≤ ∑ D ∈ Q, cost R D := by
    simpa [hq.1] using (sum_le_sum bad)
  unfold cost at hl
  rw [sum_comm] at hl
  have small (S : Finset ℕ) (hs : S ∈ R) :
      ∑ D ∈ Q, (D ∩ exceptions S).card ≤ risk j := by
    have hd : (↑Q : Set (Finset ℕ)).PairwiseDisjoint (fun D => D ∩ exceptions S) := by
      intro D hd E he hne
      exact (hq.2.2 D hd E he hne).mono inter_subset_left inter_subset_left
    rw [← card_biUnion hd,← (h.2.1 S hs).2.1]
    apply le_trans _ (risk_bound S)
    apply card_le_card
    intro x hx
    obtain ⟨D,hD,hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,fun hy =>
      disjoint_left.mp hdAB ((h.2.1 _ hs).1 hy) ((hq.2.1 _ hD).1 (mem_inter.mp hx).1)⟩
  have hu := hl.trans (sum_le_sum small)
  rw [sum_const,h.1,Nat.mul_comm m] at hu
  change n*m ≤ n*risk j at hu
  exact (Nat.mul_lt_mul_of_pos_left hm hn).not_ge hu


lemma merge_rows {m n j A B} (hj : 0 < j) (h : HasDGRIn m j A)
    (g : HasDGRIn n j B) (hd : Disjoint A B) : HasDGRIn (m+n) j (A ∪ B) := by
  obtain ⟨R,hr,hm,hR⟩ := h
  obtain ⟨Q,hq,hv,hQ⟩ := g
  have cross (S) (hs : S ∈ R) (T) (ht : T ∈ Q) : Disjoint S T :=
    hd.mono (hm _ hs).1 (hv _ ht).1
  have hdis : Disjoint R Q := by
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by rw [(hm _ ht).2.1]; exact hj)
    exact disjoint_left.mp (cross _ ht _ ht') hx hx
  refine ⟨R ∪ Q,by rw [card_union_of_disjoint hdis,hr,hq],?_,?_⟩
  · intro S hs
    rcases mem_union.mp hs with h|h
    · exact ⟨(hm _ h).1.trans subset_union_left,(hm _ h).2⟩
    · exact ⟨(hv _ h).1.trans subset_union_right,(hv _ h).2⟩
  · intro S hs T ht hne
    rcases mem_union.mp hs with h|h <;> rcases mem_union.mp ht with g|g
    · exact hR _ h _ g hne
    · exact cross _ h _ g
    · exact (cross _ g _ h).symm
    · exact hQ _ h _ g hne

/-- Trade k entire rulers for k+1 longer rows using one new point per row. -/
lemma trade (k j l m : ℕ) (A B : Finset ℕ)
    (rows : HasDGRIn (k+1) j A) (stock : HasDGRIn m (k+1) B)
    (hd : Disjoint A B) (hj : j+l=k+1) (hm : risk k+l ≤ m) :
    HasDGRIn (m+j) (k+1) (A ∪ B) := by
  induction l generalizing j m A B with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [Nat.add_comm]
    exact merge_rows (by omega) rows stock hd
  | succ l ih =>
    obtain ⟨R,hr⟩ := rows
    obtain ⟨Q,hq⟩ := stock
    have hjk : j ≤ k := by omega
    have hsmall : risk j < m := lt_of_le_of_lt (risk_mono hjk) (by omega)
    obtain ⟨D,hmD,hcost⟩ := donor hr hq (by omega) hd hsmall
    have ds := (hq.2.1 _ hmD).1
    have ext := extend_rows _ _ _ _ _ hr (hq.2.1 _ hmD).2.1
      (hd.mono Subset.rfl ds) (Or.inr hcost)
    cases m with
    | zero => omega
    | succ m =>
      have hnew : Disjoint (A ∪ D) (B \ D) := by
        apply disjoint_left.mpr
        intro x hx hy
        exact (mem_union.mp hx).elim (fun h => disjoint_left.mp hd h (mem_sdiff.mp hy).1)
          (mem_sdiff.mp hy).2
      have h := ih (j+1) m _ _ ext ⟨_,without hq hmD⟩ hnew (by omega) (by omega)
      rw [show m.succ + j = m + (j+1) by omega]
      exact transport h (union_subset (union_subset subset_union_left
        (ds.trans subset_union_right)) (sdiff_subset.trans subset_union_right))

lemma augment (k m : ℕ) (A : Finset ℕ) (stock : HasDGRIn m (k+1) A)
    (ha : (m+1)*(k+1) ≤ A.card) (hm : risk k+k ≤ m) :
    HasDGRIn (m+1) (k+1) A := by
  obtain ⟨Q,hq⟩ := stock
  have hs := support_sub hq
  have hc : k+1 ≤ (A \ supportOf Q).card := by
    rw [card_sdiff_of_subset hs,support_card hq]
    rw [Nat.succ_mul] at ha
    omega
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq hc
  have rows : HasDGRIn (k+1) 1 D := by
    refine ⟨D.image (fun a => {a}),?_,?_,?_⟩
    · rw [card_image_of_injective _ (by intro a b h; simpa using h),he]
    · intro S hs
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      simp [ha, IsSidon]
    · intro S hs T ht hn
      obtain ⟨a,_,rfl⟩ := mem_image.mp hs
      obtain ⟨b,_,rfl⟩ := mem_image.mp ht
      simpa using hn
  have hdis : Disjoint D (supportOf Q) :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hd hx)).2
  exact transport (trade k 1 k m _ _ rows ⟨Q,narrow hq Subset.rfl⟩ hdis (by omega) hm)
    (union_subset (hd.trans sdiff_subset) hs)

theorem universal_perfect (k i : ℕ) (A : Finset ℕ)
    (ha : i*(k+1) ≤ A.card)
    (hb : k^3+5*k + 6*(risk k+k-1)*(k+1) < 6*A.card) :
    HasDGRIn i (k+1) A := by
  have base : HasDGRIn (risk k+k-1+1) (k+1) A := greedy_pack _ _ _ hb
  by_cases small : i ≤ risk k+k-1+1
  · obtain ⟨R,hR,hr,hd⟩ := base
    obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq (small.trans hR.ge)
    exact ⟨Q,hc,fun S hs => hr S (hq hs),fun S hs T ht => hd S (hq hs) T (hq ht)⟩
  · have start : risk k+k-1+1 ≤ i := by omega
    clear small
    induction i, start using Nat.le_induction with
    | base => exact base
    | succ m hm ih =>
      apply augment k m A (ih ?_) ha (by omega)
      rw [Nat.succ_mul] at ha
      omega
/-- Once the ambient set is large, every packing count is determined just by cardinality. -/
theorem capacity_iff (k i : ℕ) (A : Finset ℕ)
    (hb : k^3+5*k + 6*(risk k+k-1)*(k+1) < 6*A.card) :
    HasDGRIn i (k+1) A ↔ i*(k+1) ≤ A.card := by
  refine ⟨?_,fun h => universal_perfect k i A h hb⟩
  rintro ⟨R,hR⟩
  exact (support_card hR).symm.le.trans (card_le_card (support_sub hR))

theorem capacity_ten (i : ℕ) (A : Finset ℕ) (ha : 3810 ≤ A.card) :
    HasDGRIn i 10 A ↔ i * 10 ≤ A.card :=
  capacity_iff 9 i A (by norm_num [risk]; omega)

theorem universal_ten_iff (i N : ℕ) (hi : 381 ≤ i) :
    (∀ A : Finset ℕ, A.card = N → (∀ a ∈ A, 0 < a) → HasDGRIn i 10 A) ↔ i*10 ≤ N := by
  constructor
  · intro h
    have hc : (Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    obtain ⟨R,hR⟩ := h (Icc 1 N) hc (fun a ha => (mem_Icc.mp ha).1)
    rw [← hc,← support_card hR]
    exact card_le_card (support_sub hR)
  · intro h A ha _
    exact (capacity_ten i A (by omega)).mpr (by omega)

/-- Every prescribed disjoint packing can be completed when the unused set
has enough points. All originally specified rulers are retained. -/
theorem complete_prescribed {i j k : ℕ} {R : Family} {A : Finset ℕ}
    (h : IsDGRFamily j (k+1) A R)
    (ha : (j+i)*(k+1) ≤ A.card)
    (hb : k^3+5*k + 6*(risk k+k-1)*(k+1) < 6*(A.card-j*(k+1))) :
    ∃ Q, R ⊆ Q ∧ IsDGRFamily (j+i) (k+1) A Q := by
  have hc : (A \ supportOf R).card = A.card-j*(k+1) := by
    rw [card_sdiff_of_subset (support_sub h),support_card h]
  obtain ⟨T,ht⟩ := universal_perfect k i (A \ supportOf R)
    (by rw [hc]; rw [Nat.add_mul] at ha; omega) (by rw [hc]; exact hb)
  have cross (S) (hs : S ∈ R) (U) (hu : U ∈ T) : Disjoint S U := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp ((ht.2.1 U hu).1 hy)).2 (mem_biUnion.mpr ⟨S,hs,hx⟩)
  have hd : Disjoint R T := by
    apply disjoint_left.mpr
    intro S hs hu
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [(h.2.1 S hs).2.1]; omega)
    exact disjoint_left.mp (cross _ hs _ hu) hx hx
  refine ⟨R ∪ T,subset_union_left,by rw [card_union_of_disjoint hd,h.1,ht.1],?_,?_⟩
  · intro S hs
    rcases mem_union.mp hs with hm|hm
    · exact h.2.1 S hm
    exact ⟨(ht.2.1 _ hm).1.trans sdiff_subset,(ht.2.1 _ hm).2⟩
  · intro S hs U hu hne
    rcases mem_union.mp hs with a|a <;> rcases mem_union.mp hu with b|b
    · exact h.2.2 _ a _ b hne
    · exact cross _ a _ b
    · exact (cross _ b _ a).symm
    · exact ht.2.2 _ a _ b hne
#print axioms capacity_iff
#print axioms universal_ten_iff
#print axioms complete_prescribed
end DisjointGolombRulersRefutation

#print axioms DisjointGolombRulersRefutation.capacity_ten
