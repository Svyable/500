import Gain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Each candidate block can occupy a different set of residues at each
prime. The count keeps the full product of unused choices for each block.
-/
namespace PrimePatterns.Selection
open Finset

def primes (k : ℕ) := (range (k+1)).filter Nat.Prime

def freeCount (R : ℕ → ℕ → Finset ℕ) (P : Finset ℕ) (i : ℕ) :=
  ∏ p ∈ P, (p - (R i p).card)

def Supported (R : ℕ → ℕ → Finset ℕ) (T P : Finset ℕ) : Prop :=
  ∀ p ∈ P, ∃ a < p, ∀ i ∈ T, a ∉ R i p

/-- Choose one unused class per modulus simultaneously. -/
theorem select (R : ℕ → ℕ → Finset ℕ) (P : Finset ℕ)
    (pos : ∀ p ∈ P, 0 < p) (S : Finset ℕ) :
    ∃ T ⊆ S, Supported R T P ∧
      (∑ i ∈ S, freeCount R P i) ≤ T.card * ∏ p ∈ P, p := by
  induction P using Finset.induction_on generalizing S with
  | empty => exact ⟨S, Subset.rfl, by simp [Supported], by simp [freeCount]⟩
  | @insert p P hp ih =>
    have hpos := pos p (mem_insert_self _ _)
    let U := fun a => S.filter fun i => a ∉ R i p
    let g := fun a => ∑ i ∈ U a, freeCount R P i
    obtain ⟨r,hr,hm⟩ := exists_max_image (range p) g (nonempty_range_iff.mpr (Nat.ne_of_gt hpos))
    have avg : (∑ i ∈ S, freeCount R (insert p P) i) ≤ ∑ a ∈ range p, g a := by
      simp only [g, U, sum_filter]
      rw [sum_comm (s := range p)]
      apply sum_le_sum
      intro i _
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, freeCount, prod_insert hp]
      apply Nat.mul_le_mul_right
      have he : (range p).filter (fun a => a ∉ R i p) = range p \ R i p := by
        ext a
        simp
      rw [he]
      have h := card_le_card (show range p ⊆ (range p \ R i p) ∪ R i p by
        intro a ha
        by_cases h : a ∈ R i p
        · exact mem_union.mpr (.inr h)
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha,h⟩)))
      rw [card_range] at h
      have := h.trans (card_union_le _ _)
      omega
    have tot := sum_le_sum hm
    rw [sum_const, card_range, Nat.nsmul_eq_mul] at tot
    obtain ⟨T,ht,hs,hw⟩ := ih (fun q h => pos q (mem_insert_of_mem h)) (U r)
    refine ⟨T, ht.trans (filter_subset _ _), ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with h | h
      · subst q
        exact ⟨r,mem_range.mp hr,fun i hi => (mem_filter.mp (ht hi)).2⟩
      · exact hs q h
    · refine le_trans (avg.trans tot) ?_
      rw [prod_insert hp, Nat.mul_left_comm T.card p]
      exact Nat.mul_le_mul_left _ hw

def occupied (H : Finset ℕ) (p : ℕ) := H.image fun a => a % p

def choices (H : Finset ℕ) (k : ℕ) :=
  ∏ p ∈ primes k, (p - (occupied H p).card)

def total (k : ℕ) := ∏ p ∈ primes k, p

theorem choices_pos {H : Finset ℕ} (ha : Admissible H) (k : ℕ) :
    0 < choices H k := by
  have h : (∏ _p ∈ primes k, (1 : ℕ)) ≤ choices H k := by
    apply Finset.prod_le_prod
    intro p hp
    have hpr := (mem_filter.mp hp).2
    obtain ⟨r,hr,hbad⟩ := ha p hpr
    have hs : occupied H p ⊆ (range p).erase r := by
      intro y hy
      obtain ⟨a,ham,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨hbad a ham, mem_range.mpr (Nat.mod_lt _ hpr.pos)⟩
    have he := card_le_card hs
    rw [card_erase_of_mem (mem_range.mpr hr), card_range] at he
    omega
  rw [prod_const_one] at h
  omega

/-- M slots suffice as soon as the average number of survivors exceeds m-1. -/
def slots (H : Finset ℕ) (k m : ℕ) := (m-1) * total k / choices H k + 1

theorem compatible {H : Finset ℕ} (ha : Admissible H) (k m : ℕ) (z : ℕ → ℕ) :
    ∃ T ⊆ range (slots H k m), T.card = m ∧
      ∀ p ∈ primes k, ∃ r < p, ∀ i ∈ T, ∀ a ∈ H, (z i + a) % p ≠ r := by
  let R := fun i p => (occupied H p).image fun u => (z i+u)%p
  let S := range (slots H k m)
  obtain ⟨U,hu,hs,he⟩ := select R (primes k) (fun p h => (mem_filter.mp h).2.pos) S
  have hsum : (∑ _i ∈ S, choices H k) ≤ ∑ i ∈ S, freeCount R (primes k) i := by
    apply sum_le_sum
    intro i _
    apply Finset.prod_le_prod
    intro p _
    exact Nat.sub_le_sub_left (show (R i p).card ≤ (occupied H p).card from card_image_le) _
  have hav := hsum.trans he
  rw [sum_const, Nat.nsmul_eq_mul, show S.card = slots H k m from card_range _] at hav
  have hsize : m ≤ U.card := by
    by_contra! h
    have hb := Nat.mul_le_mul_right (total k) (show U.card ≤ m-1 by omega)
    have ht := Nat.lt_mul_div_succ ((m-1)*total k) (choices_pos ha k)
    rw [Nat.mul_comm (choices H k)] at ht
    exact Nat.not_lt_of_ge (hav.trans hb) ht
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hsize
  refine ⟨T,ht.trans hu,hc,?_⟩
  intro p hp
  obtain ⟨r,hr,hn⟩ := hs _ hp
  refine ⟨r,hr,?_⟩
  intro i hi a ham h
  exact hn i (ht hi) (mem_image.mpr ⟨a%p,mem_image.mpr ⟨a,ham,rfl⟩,
    by rw [Nat.add_mod_mod]; exact h⟩)

end PrimePatterns.Selection
