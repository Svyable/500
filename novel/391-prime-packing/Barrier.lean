import Isolation

namespace PrimePatterns.Selection
open Finset
open scoped Classical

abbrev TestSeq := ℕ → Finset ℕ

def baseAt (B : TestSeq) : ℕ → ℕ
  | 0 => 0
  | i+1 => baseAt B i + (B i).sup id + 13

def mosaic (B : TestSeq) (x : ℕ) := ∃ i, ∃ a ∈ B i, x = baseAt B i + a

private theorem separate_blocks {B : TestSeq} {i j a : ℕ} (ha : a ∈ B i) (h : i < j) :
    baseAt B i + a + 13 ≤ baseAt B j := by
  have hm : ∀ j ≥ i+1, baseAt B (i+1) ≤ baseAt B j := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih => exact ih.trans ((Nat.le_add_right _ ((B l).sup id)).trans (Nat.le_add_right _ 13))
  have he : a ≤ (B i).sup id := le_sup (f := id) ha
  apply le_trans _ (hm j h)
  exact Nat.add_le_add_right (Nat.add_le_add_left he _) 13

private theorem localize {B : TestSeq} {i a d : ℕ} (ha : a ∈ B i) (hd : d < 13)
    (h : mosaic B (baseAt B i+a+d)) : a+d ∈ B i := by
  obtain ⟨j,b,hb,he⟩ := h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := separate_blocks ha hlt
    omega
  · rwa [show a+d = b by omega]
  · have := separate_blocks hb hgt
    omega

private theorem mosaic_cost (U : TestSeq) (cut : Finset ℕ → Finset ℕ) (k : ℕ) :
    let B := fun j => U j \ cut (U j)
    toll (U k) (fun a => ¬ mosaic B (baseAt B k+a)) ≤ (cut (U k)).card := by
  intro B
  have aux (bad : ℕ → Prop) (h : ∀ a ∈ U k, bad a → a ∈ cut (U k)) :
      toll (U k) bad ≤ (cut (U k)).card := by
    apply card_le_card
    intro a ha
    exact h a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  apply aux
  intro a ham hn
  by_contra h
  exact hn ⟨k,a,mem_sdiff.mpr ⟨ham,h⟩,rfl⟩

def TestsAll (U : TestSeq) : Prop := ∀ P : ℕ → Prop, Along U P ↔ Realizes P

/-- Semantic universality alone forces a positive proportion of isolated
points. Otherwise the mosaic of non-isolated points realizes every pattern
but cannot contain the four-point motif at any sufficiently late start. -/
theorem semantic_ceiling {U : TestSeq} {e : ℕ → ℕ}
    (hf : ∃ K, ∀ k ≥ K, Fits e k (U k)) (hu : TestsAll U) :
    ∃ D K : ℕ, ∀ k ≥ K, k ≤ D*(lonely (U k)).card := by
  obtain ⟨L,hL⟩ := hf
  let B := fun k => U k \ lonely (U k)
  have no : ¬ Realizes (mosaic B) := by
    intro h
    obtain ⟨z,hz,hit⟩ := h motif motif_ok (baseAt B L)
    have hz' : mosaic B z := by simpa using hit 0 (by simp [motif])
    obtain ⟨i,a,ha,he⟩ := hz'
    have hi : L ≤ i := by
      by_contra! hlt
      have := separate_blocks ha hlt
      omega
    obtain ⟨d,hd,fail⟩ := breaks_motif (hL i hi).2.1 a
    have hsmall : d < 13 := mem_range.mp ((by decide : motif ⊆ range 13) hd)
    have hm := hit d hd
    rw [he] at hm
    have hh := mem_sdiff.mp (localize ha hsmall hm)
    exact fail.elim (fun hno => hno hh.1) (fun hyes => hh.2 hyes)
  have bad : ¬ Along U (mosaic B) := fun h => no ((hu _).mp h)
  unfold Along at bad
  push Not at bad
  obtain ⟨D,K,hK⟩ := bad
  exact ⟨D,K,fun k hk => (hK k hk (baseAt B k)).trans
    (Nat.mul_le_mul_left _ (mosaic_cost U lonely k))⟩

/-- A single target without twins beats half by a fixed positive margin
for every sufficiently large size. -/
theorem half_impossible {U : TestSeq} {e : ℕ → ℕ}
    (hf : ∃ K, ∀ k ≥ K, Fits e k (U k)) (hu : TestsAll U) :
    ∃ P : ℕ → Prop, (∀ z, P z → ¬ P (z+2)) ∧
      ∃ D K : ℕ, ∀ k ≥ K, ∃ x : ℕ,
        let t := toll (U k) (fun a => ¬ P (x+a))
        2*t < k ∧ k ≤ D*(k-2*t) := by
  let B := fun k => U k \ starts (U k)
  refine ⟨mosaic B,?_,?_⟩
  · rintro z ⟨i,a,ha,rfl⟩ hz
    have hh := mem_sdiff.mp (localize ha (by decide : 2 < 13) hz)
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hh.1⟩)
  obtain ⟨D,K,hK⟩ := semantic_ceiling hf hu
  obtain ⟨L,hL⟩ := hf
  refine ⟨D,K+L+1,?_⟩
  intro k hk
  refine ⟨baseAt B k,?_⟩
  let t := toll (U k) (fun a => ¬ mosaic B (baseAt B k+a))
  have ht : t ≤ (starts (U k)).card := mosaic_cost U starts k
  obtain ⟨hc,ha,_⟩ := hL k (by omega)
  have hp := count_pairs ha
  have hlo := hK k (by omega)
  have pos : 0 < (lonely (U k)).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero,Nat.mul_zero] at hlo
    omega
  change 2*t < k ∧ k ≤ D*(k-2*t)
  exact ⟨by omega,hlo.trans (Nat.mul_le_mul_left _ (by omega))⟩

end PrimePatterns.Selection
