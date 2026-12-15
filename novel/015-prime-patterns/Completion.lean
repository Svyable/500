import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max

/-!
An exact extension cost for admissible tuples. At every specified prime, reserve
one missing residue and set arbitrary lower quotas on the other residues.
One new offset can reduce the deficit at every active prime simultaneously.
-/
namespace PrimePatterns
open Finset

def Avoids (H : Finset ℕ) (p r : ℕ) : Prop :=
  r < p ∧ ∀ h ∈ H, h % p ≠ r

def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r, Avoids H p r

def Valid (H P : Finset ℕ) (r : ℕ → ℕ) : Prop :=
  Admissible H ∧ ∀ p ∈ P, p.Prime ∧ Avoids H p (r p)

def fiber (H : Finset ℕ) (p a : ℕ) : Finset ℕ := H.filter fun h => h % p = a

def debt (H : Finset ℕ) (p r : ℕ) (quota : ℕ → ℕ) : ℕ :=
  ∑ a ∈ (range p).erase r, (quota a - (fiber H p a).card)

def cost (H P : Finset ℕ) (r : ℕ → ℕ) (q : ℕ → ℕ → ℕ) : ℕ :=
  P.sup fun p => debt H p (r p) (q p)

def Meets (A P : Finset ℕ) (r : ℕ → ℕ) (q : ℕ → ℕ → ℕ) : Prop :=
  ∀ p ∈ P, ∀ a < p, a ≠ r p → q p a ≤ (fiber A p a).card

variable {H A P : Finset ℕ} {r : ℕ → ℕ} {q : ℕ → ℕ → ℕ}

theorem large_prime {p : ℕ} (h : H.card < p) : ∃ a, Avoids H p a := by
  have hlt : (H.image (· % p)).card < (range p).card := by
    rw [card_range]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨a, ha, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨a, mem_range.mp ha, fun x hx he => hn (mem_image.mpr ⟨x, hx, he⟩)⟩

private theorem debt_zero {p b : ℕ} {f : ℕ → ℕ} :
    debt H p b f = 0 ↔ ∀ a < p, a ≠ b → f a ≤ (fiber H p a).card := by
  unfold debt
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_erase, mem_range, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h a ha hne => h a ⟨hne, ha⟩, fun h a ha => h a ha.2 ha.1⟩

private theorem debt_step {x : ℕ} (hx : x ∉ H) (p b : ℕ) (f : ℕ → ℕ) :
    debt (insert x H) p b f +
        (if x % p ∈ (range p).erase b ∧ (fiber H p (x % p)).card < f (x % p)
         then 1 else 0) = debt H p b f := by
  let S := (range p).erase b
  have keep : ∀ a, a ≠ x % p → fiber (insert x H) p a = fiber H p a := by
    intro a ha
    simp [fiber, filter_insert, Ne.symm ha]
  by_cases hm : x % p ∈ S
  · have grow : (fiber (insert x H) p (x % p)).card = (fiber H p (x % p)).card + 1 := by
      unfold fiber
      rw [filter_insert, ite_eq_left rfl, card_insert_of_notMem]
      exact fun h => hx (mem_filter.mp h).1
    unfold debt
    rw [← sum_erase_add _ _ hm, ← sum_erase_add _ (fun a => f a - (fiber H p a).card) hm]
    have he : (∑ a ∈ S.erase (x % p), (f a - (fiber (insert x H) p a).card)) =
        ∑ a ∈ S.erase (x % p), (f a - (fiber H p a).card) := by
      exact sum_congr rfl fun a ha => by rw [keep a (mem_erase.mp ha).1]
    rw [he, grow]
    change x % p ∈ (range p).erase b at hm
    simp only [hm, true_and]
    have arith (a b c : ℕ) : a + (b - (c+1)) + (if c < b then 1 else 0) = a + (b-c) := by
      split <;> omega
    exact arith _ _ _
  · rw [ite_eq_right (fun h => hm h.1), Nat.add_zero]
    exact sum_congr rfl fun a ha => by rw [keep a (fun he => hm (he ▸ ha))]

private theorem debt_bound (h : H ⊆ A) (p b : ℕ) (f : ℕ → ℕ) :
    debt H p b f ≤ debt A p b f + (A.card - H.card) := by
  suffices ∀ S : Finset ℕ, debt H p b f ≤ debt (S ∪ H) p b f + S.card by
    simpa [sdiff_union_of_subset h, card_sdiff_of_subset h] using this (A \ H)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [insert_union, card_insert_of_notMem hx]
    by_cases hin : x ∈ S ∪ H
    · rw [insert_eq_of_mem hin]
      omega
    · have hs := debt_step hin p b f
      split at hs <;> omega

/-- CRT above a cutoff, with no constraint on the sizes of the chosen primes. -/
private theorem lift_residues (T : Finset ℕ) (hp : ∀ p ∈ T, Nat.Prime p)
    (a : ℕ → ℕ) (ha : ∀ p ∈ T, a p < p) (L : ℕ) :
    ∃ x > L, ∀ p ∈ T, x % p = a p := by
  let z := Nat.chineseRemainderOfFinset a id T (fun p h => (hp p h).ne_zero)
    (fun p h u hu hne => (Nat.coprime_primes (hp p h) (hp u hu)).mpr hne)
  let D := (T.sup id).factorial
  refine ⟨z.val + (L+1)*D, ?_, ?_⟩
  · have h := Nat.le_mul_of_pos_right (L+1) (show 0 < D from Nat.factorial_pos _)
    omega
  · intro p h
    have hd : p ∣ D := Nat.dvd_factorial (hp p h).pos (le_sup (f := id) h)
    have hz : z.val % p = a p % p := z.property p h
    obtain ⟨u, hu⟩ := hd
    rw [hu, ← Nat.mul_assoc, Nat.mul_comm (L+1) p, Nat.mul_assoc,
      Nat.add_mul_mod_self_left, hz, Nat.mod_eq_of_lt (ha p h)]

private theorem choose_residue (p b : ℕ) (f : ℕ → ℕ) (hp : p.Prime)
    (H : Finset ℕ) :
    ∃ a < p, a ≠ b ∧ (debt H p b f ≠ 0 → (fiber H p a).card < f a) := by
  by_cases h : debt H p b f = 0
  · have := hp.two_le
    by_cases he : b = 0
    · exact ⟨1, by omega, by omega, fun hn => False.elim (hn h)⟩
    · exact ⟨0, hp.pos, Ne.symm he, fun hn => False.elim (hn h)⟩
  · rw [debt_zero] at h
    push Not at h
    obtain ⟨a, ha, hne, hd⟩ := h
    exact ⟨a, ha, hne, fun _ => hd⟩

private theorem extend_one (hv : Valid H P r) (q : ℕ → ℕ → ℕ) (L : ℕ) :
    ∃ x > L, x ∉ H ∧ Valid (insert x H) P r ∧
      ∀ p ∈ P, debt (insert x H) p (r p) (q p) = debt H p (r p) (q p) - 1 := by
  classical
  let T := P ∪ ((range (H.card+2)).filter Nat.Prime)
  have prime : ∀ p ∈ T, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (hv.2 p h).1
    · exact (mem_filter.mp h).2
  have select : ∀ p : ℕ, ∃ a : ℕ, p ∈ T →
      a < p ∧ (∃ b, Avoids H p b ∧ a ≠ b) ∧
      (p ∈ P → a ≠ r p ∧
        (debt H p (r p) (q p) ≠ 0 → (fiber H p a).card < q p a)) := by
    intro p
    by_cases ht : p ∈ T
    · have hp := prime p ht
      by_cases h : p ∈ P
      · obtain ⟨a, ha, hn, hd⟩ := choose_residue p (r p) (q p) hp H
        exact ⟨a, fun _ => ⟨ha, ⟨r p, (hv.2 p h).2, hn⟩, fun _ => ⟨hn, hd⟩⟩⟩
      · obtain ⟨b, hb⟩ := hv.1 p hp
        obtain ⟨a, ha, hn, _⟩ := choose_residue p b (q p) hp H
        exact ⟨a, fun _ => ⟨ha, ⟨b, hb, hn⟩, fun hi => False.elim (h hi)⟩⟩
    · exact ⟨0, fun hi => False.elim (ht hi)⟩
  choose a ha using select
  obtain ⟨x, hx, hxmod⟩ := lift_residues T prime a (fun p h => (ha p h).1) (max L (H.sup id))
  have fresh : x ∉ H := fun h =>
    (Nat.not_le_of_gt hx) (le_trans (le_sup (f := id) h) (le_max_right _ _))
  have keep (p b : ℕ) (ht : p ∈ T) (hb : Avoids H p b) (hne : a p ≠ b) :
      Avoids (insert x H) p b := by
    refine ⟨hb.1, ?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl | hm
    · exact (hxmod _ ht).symm ▸ hne
    · exact hb.2 _ hm
  refine ⟨x, lt_of_le_of_lt (le_max_left _ _) hx, fresh, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    by_cases ht : p ∈ T
    · obtain ⟨b, hb, hn⟩ := (ha _ ht).2.1
      exact ⟨b, keep p b ht hb hn⟩
    · apply large_prime
      rw [card_insert_of_notMem fresh]
      exact lt_of_not_ge fun h => ht (mem_union_right _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega), hp⟩))
  · intro p h
    have ht : p ∈ T := mem_union_left _ h
    exact ⟨(hv.2 p h).1, keep _ _ ht (hv.2 p h).2 ((ha _ ht).2.2 h).1⟩
  · intro p h
    have ht : p ∈ T := mem_union_left _ h
    have hs := debt_step fresh p (r p) (q p)
    rw [hxmod p ht] at hs
    have hmem := mem_erase.mpr ⟨((ha p ht).2.2 h).1, mem_range.mpr (ha p ht).1⟩
    by_cases hd : debt H p (r p) (q p) = 0
    · omega
    · rw [ite_eq_left ⟨hmem, ((ha p ht).2.2 h).2 hd⟩] at hs
      omega

/-- The minimum number of *additional* offsets is the maximum total deficit
over the chosen primes. Every larger budget works too, above any cutoff. -/
theorem completion_iff (hv : Valid H P r) (q : ℕ → ℕ → ℕ) (k L : ℕ) :
    (∃ A : Finset ℕ, H ⊆ A ∧ A.card = H.card + k ∧ Valid A P r ∧
      Meets A P r q ∧ ∀ x ∈ A, x ∉ H → L < x) ↔ cost H P r q ≤ k := by
  constructor
  · rintro ⟨A, hs, hc, _, hm, _⟩
    apply Finset.sup_le_iff.mpr
    intro p hp
    have hh := debt_bound hs p (r p) (q p)
    rw [debt_zero.mpr (hm p hp), hc] at hh
    simpa using hh
  · induction k generalizing H with
    | zero =>
      intro hk
      refine ⟨H, Subset.rfl, rfl, hv, ?_, fun _ h hn => False.elim (hn h)⟩
      intro p hp
      exact debt_zero.mp (Nat.eq_zero_of_le_zero (Finset.sup_le_iff.mp hk _ hp))
    | succ k ih =>
      intro hk
      obtain ⟨x, hx, hf, hv', hd⟩ := extend_one hv q L
      have hcost : cost (insert x H) P r q ≤ k := by
        apply Finset.sup_le_iff.mpr
        intro p hp
        rw [hd p hp]
        have h := Finset.sup_le_iff.mp hk p hp
        exact Nat.sub_le_iff_le_add.mpr h
      obtain ⟨A, hs, hc, hva, hm, ht⟩ := ih hv' hcost
      rw [card_insert_of_notMem hf] at hc
      refine ⟨A, (subset_insert _ _).trans hs, by omega, hva, hm, ?_⟩
      intro y hy hn
      by_cases he : y = x
      · exact he.symm ▸ hx
      · exact ht _ hy (fun h => (mem_insert.mp h).elim he hn)

/-- Arbitrary padding, with all new points beyond a prescribed cutoff. -/
theorem pad (ha : Admissible H) {k : ℕ} (hk : H.card ≤ k) (L : ℕ) :
    ∃ A : Finset ℕ, H ⊆ A ∧ A.card = k ∧ Admissible A ∧ ∀ x ∈ A, x ∉ H → L < x := by
  have hv : Valid H ∅ (fun _ => 0) := ⟨ha, by simp⟩
  obtain ⟨A, hs, hc, hv', _, ht⟩ :=
    (completion_iff hv (fun _ _ => 0) (k - H.card) L).mpr (by simp [cost])
  exact ⟨A, hs, by omega, hv'.1, ht⟩
end PrimePatterns
