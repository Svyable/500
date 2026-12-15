import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
A six-point tile shows that the quadratic order of the extension window
cannot be reduced.  Two periodic switches telescope independently against
the tile.  Their superposition has a negative coefficient once per common
period, resulting in an arbitrarily long binary patch with a forced collision
at the very next equation to its left.
-/

namespace Atlas426.WindowLower

private def pulse (m x : ℤ) : ℤ := if m ∣ x then 1 else 0

private theorem pulse_sub (m t : ℤ) : pulse m (t-m) = pulse m t := by
  unfold pulse
  have h : m ∣ t-m ↔ m ∣ t := by
    constructor
    · intro h
      simpa using Int.dvd_add h (Int.dvd_refl m)
    · intro h
      exact Int.dvd_sub h (Int.dvd_refl m)
  simp only [h]

private def flick (a t : ℤ) := pulse (2*a) (t-a) - pulse (2*a) t
private def roll (b t : ℤ) := pulse (3*b) (t-b) - pulse (3*b) t

private theorem flick_cancel (a t : ℤ) : flick a t + flick a (t-a) = 0 := by
  unfold flick
  rw [show t-a-a = t-2*a by omega, pulse_sub]
  omega

private theorem roll_cancel (b t : ℤ) :
    roll b t + roll b (t-b) + roll b (t-2*b) = 0 := by
  unfold roll
  rw [show t-b-b = t-2*b by omega, show t-2*b-b = t-3*b by omega, pulse_sub]
  omega

private def value (k t : ℤ) : ℤ :=
  pulse 6 t + flick (12*k+3) t + roll (6*k+2) t

/-- The six translates, grouped as two rows of three. -/
def tile (k : ℤ) : Finset ℤ :=
  {0, 6*k+2, 12*k+4, 12*k+3, 18*k+5, 24*k+7}

/-- We only require agreement on a finite interval of this set. -/
def pattern (k : ℤ) : Set ℤ := {z | value k z = 1}

private theorem pair (k t : ℤ) :
    pulse 6 t + pulse 6 (t-(12*k+3)) = pulse 3 t := by
  unfold pulse
  split_ifs <;> omega

private theorem triple (k t : ℤ) :
    pulse 3 t + pulse 3 (t-(6*k+2)) + pulse 3 (t-2*(6*k+2)) = 1 := by
  unfold pulse
  split_ifs <;> omega

private theorem six (k t : ℤ) :
    value k t + value k (t-(6*k+2)) + value k (t-(12*k+4)) +
    value k (t-(12*k+3)) + value k (t-(18*k+5)) + value k (t-(24*k+7)) = 1 := by
  have h₁ := pair k t
  have h₂ := pair k (t-(6*k+2))
  have h₃ := pair k (t-2*(6*k+2))
  have h₄ := triple k t
  have f₁ := flick_cancel (12*k+3) t
  have f₂ := flick_cancel (12*k+3) (t-(6*k+2))
  have f₃ := flick_cancel (12*k+3) (t-2*(6*k+2))
  have r₁ := roll_cancel (6*k+2) t
  have r₂ := roll_cancel (6*k+2) (t-(12*k+3))
  unfold value
  rw [show t-(6*k+2)-(12*k+3) = t-(18*k+5) by omega] at h₂ f₂
  rw [show t-2*(6*k+2)-(12*k+3) = t-(24*k+7) by omega] at h₃ f₃
  rw [show t-(12*k+3)-(6*k+2) = t-(18*k+5) by omega,
    show t-(12*k+3)-2*(6*k+2) = t-(24*k+7) by omega] at r₂
  rw [show t-2*(6*k+2) = t-(12*k+4) by omega] at h₃ f₃ h₄ r₁
  omega

/-- The distance between successive failed bits. -/
def separation (k : ℤ) := 6*(4*k+1)*(3*k+1)

private theorem no_double {k z : ℤ} (hz : 0 < z) (hz' : z < separation k)
    (ha : 2*(12*k+3) ∣ z) (hb : 3*(6*k+2) ∣ z) : False := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have H : separation k ∣ z := by
    refine ⟨4*u-3*v, ?_⟩
    calc
      z = 4*(3*k+1)*z - 3*(4*k+1)*z := by ring
      _ = 4*(3*k+1)*(2*(12*k+3)*u) - 3*(4*k+1)*(3*(6*k+2)*v) := by
        exact congrArg₂ (· - ·) (congrArg (4*(3*k+1)*·) hu) (congrArg (3*(4*k+1)*·) hv)
      _ = separation k * (4*u-3*v) := by unfold separation; ring
  exact (not_le.mpr hz') (Int.le_of_dvd hz H)

private theorem residueA {k z : ℤ} (h : 2*(12*k+3) ∣ z) : 6 ∣ z :=
  Int.dvd_trans (show (6:ℤ) ∣ 2*(12*k+3) by omega) h

private theorem residueB {k z : ℤ} (h : 3*(6*k+2) ∣ z) : 6 ∣ z :=
  Int.dvd_trans (show (6:ℤ) ∣ 3*(6*k+2) by omega) h

private theorem binary {k z : ℤ} (hz : 0 < z) (hz' : z < separation k) :
    value k z = 0 ∨ value k z = 1 := by
  have ha : 2*(12*k+3) ∣ z → 6 ∣ z := residueA
  have hb : 3*(6*k+2) ∣ z → 6 ∣ z := residueB
  have ha' : 2*(12*k+3) ∣ z-(12*k+3) → 6 ∣ z-(12*k+3) := residueA
  have hb' : 3*(6*k+2) ∣ z-(6*k+2) → 6 ∣ z-(6*k+2) := residueB
  have hnot := no_double hz hz'
  unfold value flick roll pulse
  by_cases h : 6 ∣ z
  · have h₁ : ¬ 2*(12*k+3) ∣ z-(12*k+3) := fun hx => by have := ha' hx; omega
    have h₂ : ¬ 3*(6*k+2) ∣ z-(6*k+2) := fun hx => by have := hb' hx; omega
    rw [if_pos h, if_neg h₁, if_neg h₂]
    by_cases H : 2*(12*k+3) ∣ z
    · rw [if_pos H, if_neg (hnot H)]
      omega
    · rw [if_neg H]
      split <;> omega
  · rw [if_neg h, if_neg (mt ha h), if_neg (mt hb h)]
    by_cases H : 2*(12*k+3) ∣ z-(12*k+3)
    · have h₂ : ¬ 3*(6*k+2) ∣ z-(6*k+2) := fun hx => by
        have := ha' H
        have := hb' hx
        omega
      rw [if_pos H, if_neg h₂]
      omega
    · rw [if_neg H]
      split <;> omega

private theorem selected (k : ℤ) : (12*k+3 ∈ pattern k) ∧ (6*k+2 ∈ pattern k) := by
  have h₁ : ¬ 2*(12*k+3) ∣ 12*k+3 := fun h => by have := residueA h; omega
  have h₂ : ¬ 3*(6*k+2) ∣ 12*k+3 := fun h => by have := residueB h; omega
  have h₃ : ¬ 3*(6*k+2) ∣ 12*k+3-(6*k+2) := fun h => by have := residueB h; omega
  have h₄ : ¬ 2*(12*k+3) ∣ 6*k+2 := fun h => by have := residueA h; omega
  have h₅ : ¬ 3*(6*k+2) ∣ 6*k+2 := fun h => by have := residueB h; omega
  have h₆ : ¬ 2*(12*k+3) ∣ 6*k+2-(12*k+3) := fun h => by have := residueA h; omega
  change value k _ = 1 ∧ value k _ = 1
  have h₇ : ¬ (6:ℤ) ∣ 12*k+3 := by omega
  have h₈ : ¬ (6:ℤ) ∣ 6*k+2 := by omega
  simp [value, flick, roll, pulse, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

private theorem total {k : ℤ} (hk : 0 < k) (t : ℤ) {c : ℤ → ℤ}
    (h : c t + c (t-(6*k+2)) + c (t-(12*k+4)) +
    c (t-(12*k+3)) + c (t-(18*k+5)) + c (t-(24*k+7)) = 1) :
    (∑ a ∈ tile k, c (t-a)) = 1 := by
  unfold tile
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton, sub_zero]
  · omega
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private theorem nonneg (F : Finset ℤ) (c : ℤ → ℤ) (h : ∀ a ∈ F, 0 ≤ c a) :
    0 ≤ ∑ a ∈ F, c a := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Int.add_nonneg (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem unique {F : Finset ℤ} {c : ℤ → ℤ} {t : ℤ}
    (hs : (∑ a ∈ F, c (t-a)) = 1)
    (hc : ∀ a ∈ F, c (t-a) = 0 ∨ c (t-a) = 1) :
    ∃! u : ℤ × ℤ, u.1 ∈ F ∧ c u.2 = 1 ∧ u.1 + u.2 = t := by
  have hex : ∃ a ∈ F, c (t-a) ≠ 0 := by
    by_contra! h
    have hzero : (∑ a ∈ F, c (t-a)) = 0 := Finset.sum_eq_zero h
    omega
  obtain ⟨a, ha, hne⟩ := hex
  have ha' := (hc a ha).resolve_left hne
  refine ⟨(a, t-a), ⟨ha, ha', by omega⟩, ?_⟩
  rintro ⟨b,d⟩ ⟨hb, hd, ht⟩
  change c d = 1 at hd
  change b + d = t at ht
  change b ∈ F at hb
  have heq : b = a := by
    by_contra hba
    have hm : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hba,hb⟩
    have h₁ : (∑ x ∈ F.erase a, c (t-x)) + c (t-a) = ∑ x ∈ F, c (t-x) :=
      Finset.sum_erase_add F (fun x => c (t-x)) ha
    have h₂ : (∑ x ∈ (F.erase a).erase b, c (t-x)) + c (t-b) =
        ∑ x ∈ F.erase a, c (t-x) :=
      Finset.sum_erase_add (F.erase a) (fun x => c (t-x)) hm
    have h₃ : 0 ≤ ∑ x ∈ (F.erase a).erase b, c (t-x) := by
      apply nonneg ((F.erase a).erase b) (fun x => c (t-x))
      intro x hx
      change 0 ≤ c (t-x)
      rcases hc x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) with H | H <;> omega
    have h₄ : c (t-b) = 1 := by rwa [show t-b = d by omega]
    omega
  subst b
  exact Prod.ext rfl (show d = t-a by omega)

private theorem edges {k : ℤ} (hk : 0 < k) {a : ℤ} (ha : a ∈ tile k) :
    0 ≤ a ∧ a ≤ 24*k+7 := by
  simp only [tile, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

/-- Each underlying tile admits the ordinary period-six tiling. -/
theorem tileable {k : ℤ} (hk : 0 < k) :
    ∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ tile k ∧ 6 ∣ u.2 ∧ u.1 + u.2 = t := by
  intro t
  have ht : (∑ a ∈ tile k, pulse 6 (t-a)) = 1 := by
    apply total hk t
    have h₁ := pair k t
    have h₂ := pair k (t-(6*k+2))
    have h₃ := pair k (t-2*(6*k+2))
    have h₄ := triple k t
    rw [show t-(6*k+2)-(12*k+3) = t-(18*k+5) by omega] at h₂
    rw [show t-2*(6*k+2)-(12*k+3) = t-(24*k+7) by omega] at h₃
    rw [show t-2*(6*k+2) = t-(12*k+4) by omega] at h₃ h₄
    omega
  have hu := unique ht (by intro a _; unfold pulse; split <;> simp)
  simpa [pulse] using hu

/-- All equations strictly between the two adjacent defect zones are valid. -/
theorem local_pairs {k : ℤ} (hk : 0 < k) :
    ∀ t : ℤ, 24*k+8 ≤ t → t < separation k →
      ∃! u : ℤ × ℤ, u.1 ∈ tile k ∧ u.2 ∈ pattern k ∧ u.1 + u.2 = t := by
  intro t ht ht'
  refine unique (total hk t (c := value k) (six k t)) ?_
  intro a ha
  have := edges hk ha
  exact binary (by omega) (by omega)

/-- The two specified positions alone force two representations of 24k+7. -/
theorem collision (k : ℤ) (B : Set ℤ) (ha : 12*k+3 ∈ B) (hb : 6*k+2 ∈ B) :
    ¬ (∃! u : ℤ × ℤ, u.1 ∈ tile k ∧ u.2 ∈ B ∧ u.1 + u.2 = 24*k+7) := by
  rintro ⟨u, _, hu⟩
  have h₁ := hu (12*k+4, 12*k+3) ⟨by simp [tile], ha, by omega⟩
  have h₂ := hu (18*k+5, 6*k+2) ⟨by simp [tile], hb, by omega⟩
  have : (12*k+4 : ℤ) = 18*k+5 := congrArg Prod.fst (h₁.trans h₂.symm)
  omega

/-- For each D = 24k+7 with k positive, a six-point tile has a patch of
(D²−8D−9)/8 consecutive valid equations whose specified complement cannot be
extended to a tiling. In fact no extension can even preserve all the occupied
positions of the patch. -/
theorem quadratic_obstruction (k : ℤ) (hk : 0 < k) :
    ∃ (F : Finset ℤ) (h : F.Nonempty) (C : Set ℤ) (s : ℤ) (n : ℕ),
      F.card = 6 ∧ F.min' h = 0 ∧ F.max' h = 24*k+7 ∧
      8*((n : ℤ) + (F.max' h - F.min' h)) + 9 = (F.max' h - F.min' h)^2 ∧
      (∀ t : ℤ, s ≤ t → t < s + (n : ℤ) →
        ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t) ∧
      ¬ ∃ B : Set ℤ,
        (∀ i, s - F.max' h ≤ i → i < s + n - F.min' h → i ∈ C → i ∈ B) ∧
        (∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ B ∧ u.1 + u.2 = t) := by
  have h₀ : (0:ℤ) ∈ tile k := by simp [tile]
  have hD : 24*k+7 ∈ tile k := by simp [tile]
  have h : (tile k).Nonempty := ⟨0,h₀⟩
  have lo : (tile k).min' h = 0 :=
    le_antisymm (Finset.min'_le _ _ h₀) (edges hk (Finset.min'_mem _ h)).1
  have hi : (tile k).max' h = 24*k+7 :=
    le_antisymm (edges hk (Finset.max'_mem _ h)).2 (Finset.le_max' _ _ hD)
  let n := (separation k - (24*k+8)).toNat
  have hn : (n : ℤ) = separation k - (24*k+8) := by
    unfold n
    apply Int.toNat_of_nonneg
    rw [show separation k - (24*k+8) = 72*(k*k)+18*k-2 by unfold separation; ring]
    have := Int.mul_nonneg hk.le hk.le
    omega
  have hn' : 24*k+8+(n : ℤ) = separation k := by omega
  refine ⟨tile k, h, pattern k, 24*k+8, n, ?_, lo, hi, ?_, ?_, ?_⟩
  · unfold tile
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rw [lo, hi, hn]
    unfold separation
    ring
  · rw [hn']
    exact local_pairs hk
  · rintro ⟨B,hB,hall⟩
    rw [hi, lo] at hB
    exact collision k B (hB _ (by omega) (by omega) (selected k).1)
      (hB _ (by omega) (by omega) (selected k).2) (hall _)

end Atlas426.WindowLower
#print axioms Atlas426.WindowLower.tileable
#print axioms Atlas426.WindowLower.local_pairs
#print axioms Atlas426.WindowLower.quadratic_obstruction
