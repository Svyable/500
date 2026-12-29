/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Semantics
@[expose] public section
namespace C9Loss4

theorem foldStep_bit_iff {α : Type} (stepFn : Nat → α → Nat) (P : α → Prop)
    (i : Nat) (hstep : ∀ a x, (stepFn a x).testBit i = true ↔ a.testBit i = true ∨ P x)
    (xs : List α) (a : Nat) :
    (xs.foldl stepFn a).testBit i = true ↔ a.testBit i = true ∨ ∃ x ∈ xs, P x := by
  induction xs generalizing a with
  | nil => simp
  | cons x rs ih =>
    rw [List.foldl_cons,ih,hstep]
    constructor
    · intro h
      rcases h with (ha | hx) | ⟨y,hy,hp⟩
      · exact Or.inl ha
      · exact Or.inr ⟨x,by simp,hx⟩
      · exact Or.inr ⟨y,by simp [hy],hp⟩
    · intro h
      rcases h with ha | ⟨y,hy,hp⟩
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl (Or.inr hp)
        · exact Or.inr ⟨y,hy,hp⟩

theorem arc2_bit (ls : List Nat) (i : Nat) :
    (arc2 ls).testBit i = true ↔ ∃ k ∈ ls, i = (k+8)%9 ∨ i = k := by
  unfold arc2
  have h := foldStep_bit_iff (fun a k => a ||| bit ((k+8)%9) ||| bit k)
    (fun k => i = (k+8)%9 ∨ i = k) i (by
      intro a k
      simp [Nat.testBit_or,bit_testBit_iff,or_assoc]) ls 0
  simpa using h

theorem arc4_bit (ls : List Nat) (i : Nat) :
    (arc4 ls).testBit i = true ↔
      ∃ k ∈ ls, i = (k+7)%9 ∨ i = (k+8)%9 ∨ i = k ∨ i = (k+1)%9 := by
  unfold arc4
  have h := foldStep_bit_iff
    (fun a k => a ||| bit ((k+7)%9) ||| bit ((k+8)%9) ||| bit k ||| bit ((k+1)%9))
    (fun k => i = (k+7)%9 ∨ i = (k+8)%9 ∨ i = k ∨ i = (k+1)%9) i (by
      intro a k
      simp [Nat.testBit_or,bit_testBit_iff,or_assoc]) ls 0
  simpa using h

theorem unionAt_bit (masks xs : List Nat) (i : Nat) :
    (unionAt masks xs).testBit i = true ↔ ∃ x ∈ xs, (masks.getD x 0).testBit i = true := by
  unfold unionAt
  have h := foldStep_bit_iff (fun a x => a ||| masks.getD x 0)
    (fun x => (masks.getD x 0).testBit i = true) i (by
      intro a x
      simp) xs 0
  simpa using h

def Bounded9 (m : Nat) : Prop := ∀ i, 9 ≤ i → m.testBit i = false

theorem bounded9_or (a b : Nat) (ha : Bounded9 a) (hb : Bounded9 b) :
    Bounded9 (a ||| b) := by
  intro i hi
  simp [ha i hi,hb i hi]

theorem arc2_bounded (ls : List Nat) (h : ∀ k ∈ ls, k < 9) : Bounded9 (arc2 ls) := by
  intro i hi
  cases he : (arc2 ls).testBit i with
  | false => rfl
  | true =>
    obtain ⟨k,hk,hki⟩ := (arc2_bit ls i).mp he
    have hlt := h k hk
    have hm : (k+8)%9 < 9 := Nat.mod_lt _ (by decide)
    rcases hki with hki | hki <;> omega

theorem arc4_bounded (ls : List Nat) (h : ∀ k ∈ ls, k < 9) : Bounded9 (arc4 ls) := by
  intro i hi
  cases he : (arc4 ls).testBit i with
  | false => rfl
  | true =>
    obtain ⟨k,hk,hki⟩ := (arc4_bit ls i).mp he
    have hlt := h k hk
    have hm₁ : (k+7)%9 < 9 := Nat.mod_lt _ (by decide)
    have hm₂ : (k+8)%9 < 9 := Nat.mod_lt _ (by decide)
    have hm₃ : (k+1)%9 < 9 := Nat.mod_lt _ (by decide)
    rcases hki with hki | hki | hki | hki <;> omega

theorem unionAt_bounded (masks xs : List Nat)
    (h : ∀ x ∈ xs, Bounded9 (masks.getD x 0)) : Bounded9 (unionAt masks xs) := by
  intro i hi
  cases he : (unionAt masks xs).testBit i with
  | false => rfl
  | true =>
    obtain ⟨x,hx,ht⟩ := (unionAt_bit masks xs i).mp he
    rw [h x hx i hi] at ht
    contradiction

theorem all9_bit (i : Nat) : all9.testBit i = decide (i < 9) := by
  change (511 : Nat).testBit i = _
  have h : (511 : Nat) = 2^9-1 := by decide
  rw [h,Nat.testBit_two_pow_sub_one]

theorem mask_eq_all9_iff (m : Nat) (hb : Bounded9 m) :
    (m == all9) = true ↔ ∀ i, i < 9 → m.testBit i = true := by
  constructor
  · intro h i hi
    have hm : m = all9 := by simpa using h
    rw [hm,all9_bit]
    simp [hi]
  · intro h
    have hm : m = all9 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [all9_bit]
      by_cases hi : i < 9
      · simp [hi,h i hi]
      · simp [hi,hb i (by omega)]
    simp [hm]

theorem ppCover_iff (d : Data) (pp : List Edge) (e : Edge)
    (ha2 : ∀ u, Bounded9 (d.a2.getD u 0))
    (ha4 : ∀ u, Bounded9 (d.a4.getD u 0)) :
    ppCover d pp e = true ↔ ∀ i, i < 9 →
      (d.a4.getD e.1 0).testBit i = true ∨ (d.a4.getD e.2 0).testBit i = true ∨
      ∃ u ∈ removeLabel (neighbours pp e.1) e.2 ++ removeLabel (neighbours pp e.2) e.1,
        (d.a2.getD u 0).testBit i = true := by
  unfold ppCover
  rw [mask_eq_all9_iff _ (bounded9_or _ _ (bounded9_or _ _ (ha4 _) (ha4 _))
    (unionAt_bounded _ _ (fun u _ => ha2 u)))]
  simp [Nat.testBit_or,unionAt_bit,or_assoc]

theorem crossCover_iff (d : Data) (p : PPData) (s : List Nat)
    (ha2 : ∀ u, Bounded9 (d.a2.getD u 0))
    (ha4 : ∀ u, Bounded9 (d.a4.getD u 0)) :
    crossCover d p s = true ↔ ∀ u ∈ s, ∀ i, i < 9 →
      (d.a4.getD u 0).testBit i = true ∨
      (∃ v ∈ neighbours p.pp u, (d.a2.getD v 0).testBit i = true) ∨
      ∃ v ∈ removeLabel s u, (d.a2.getD v 0).testBit i = true := by
  unfold crossCover
  rw [List.all_eq_true]
  constructor
  · intro h u hu
    have hh := h u hu
    rw [mask_eq_all9_iff _ (bounded9_or _ _ (bounded9_or _ _ (ha4 _)
      (unionAt_bounded _ _ (fun v _ => ha2 v))) (unionAt_bounded _ _ (fun v _ => ha2 v)))] at hh
    simpa [Nat.testBit_or,unionAt_bit,or_assoc] using hh
  · intro h u hu
    rw [mask_eq_all9_iff _ (bounded9_or _ _ (bounded9_or _ _ (ha4 _)
      (unionAt_bounded _ _ (fun v _ => ha2 v))) (unionAt_bounded _ _ (fun v _ => ha2 v)))]
    simpa [Nat.testBit_or,unionAt_bit,or_assoc] using h u hu
end C9Loss4

#print axioms C9Loss4.foldStep_bit_iff
#print axioms C9Loss4.arc2_bit
#print axioms C9Loss4.arc4_bit
#print axioms C9Loss4.unionAt_bit
#print axioms C9Loss4.bounded9_or
#print axioms C9Loss4.arc2_bounded
#print axioms C9Loss4.arc4_bounded
#print axioms C9Loss4.unionAt_bounded
#print axioms C9Loss4.all9_bit
#print axioms C9Loss4.mask_eq_all9_iff
#print axioms C9Loss4.ppCover_iff
#print axioms C9Loss4.crossCover_iff
