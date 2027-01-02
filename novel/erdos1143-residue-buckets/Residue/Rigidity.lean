/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Residue.Parity
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Equality rigidity for saturated parity capacities

The equality case of the native three-bucket parity bound forces
all residue-pair capacities to be saturated. A cubic counting
identity forces a purely even and a purely odd residue bucket.
An exact extremal affine argument then rules out a nontrivial
balanced AP transversal system.
-/

@[expose] public section

namespace Erdos1143Residue

open Finset

theorem parityBucket_card_sum (S : Finset ℕ) (r : ℕ) :
    (parityBucket S r 0).card + (parityBucket S r 1).card = (bucket S r).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := bucket S r) (fun x => x % 2 = 0)
  have he : (bucket S r).filter (fun x => ¬ x % 2 = 0) = parityBucket S r 1 := by
    ext x
    simp only [parityBucket, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, hodd⟩
      exact ⟨hx, by omega⟩
  rw [he] at h
  exact h

theorem pair_capacity_sum (S : Finset ℕ) (r s : ℕ) :
    pairCapacity S r s true + pairCapacity S r s false =
      (bucket S r).card * (bucket S s).card := by
  calc
    _ = ((parityBucket S r 0).card + (parityBucket S r 1).card) *
        ((parityBucket S s 0).card + (parityBucket S s 1).card) := by
      simp [pairCapacity]
      ring
    _ = _ := by simp only [parityBucket_card_sum]

/-- Simultaneous equality saturates all three cross-residue pair counts. -/
theorem parity_saturated_pairs (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hs : parityCapacity (covered P a k) true = P.card)
    (ho : parityCapacity (covered P a k) false = 2 * P.card) :
    ∀ r s, r < 3 → s < 3 → r ≠ s →
      (bucket (covered P a k) r).card * (bucket (covered P a k) s).card = P.card := by
  let S := covered P a k
  have h01 := pair_bucket_capacity P a k M 0 1 hp hk (by decide) (by decide) (by decide)
  have h02 := pair_bucket_capacity P a k M 0 2 hp hk (by decide) (by decide) (by decide)
  have h12 := pair_bucket_capacity P a k M 1 2 hp hk (by decide) (by decide) (by decide)
  have s01 := pair_capacity_sum S 0 1
  have s02 := pair_capacity_sum S 0 2
  have s12 := pair_capacity_sum S 1 2
  change parityCapacity S true = P.card at hs
  change parityCapacity S false = 2 * P.card at ho
  unfold parityCapacity at hs ho
  change P.card ≤ (bucket S 0).card * (bucket S 1).card at h01
  change P.card ≤ (bucket S 0).card * (bucket S 2).card at h02
  change P.card ≤ (bucket S 1).card * (bucket S 2).card at h12
  have e01 : (bucket S 0).card * (bucket S 1).card = P.card := by omega
  have e02 : (bucket S 0).card * (bucket S 2).card = P.card := by omega
  have e12 : (bucket S 1).card * (bucket S 2).card = P.card := by omega
  intro r s hr ht hne
  have hcases : (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨
      (r = 1 ∧ s = 0) ∨ (r = 1 ∧ s = 2) ∨
      (r = 2 ∧ s = 0) ∨ (r = 2 ∧ s = 1) := by omega
  rcases hcases with h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
  · exact e01
  · exact e02
  · simpa only [Nat.mul_comm] using e01
  · exact e12
  · simpa only [Nat.mul_comm] using e02
  · simpa only [Nat.mul_comm] using e12

/-- Every saturated bucket has the same positive size. -/
theorem parity_balanced (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hP : P.Nonempty)
    (hs : parityCapacity (covered P a k) true = P.card)
    (ho : parityCapacity (covered P a k) false = 2 * P.card) :
    ∃ t : ℕ, 0 < t ∧ P.card = t * t ∧
      ∀ r < 3, (bucket (covered P a k) r).card = t := by
  let S := covered P a k
  let x := (bucket S 0).card
  let y := (bucket S 1).card
  let z := (bucket S 2).card
  have e01 : x * y = P.card := parity_saturated_pairs P a k M hp hk hs ho 0 1
    (by decide) (by decide) (by decide)
  have e02 : x * z = P.card := parity_saturated_pairs P a k M hp hk hs ho 0 2
    (by decide) (by decide) (by decide)
  have e12 : y * z = P.card := parity_saturated_pairs P a k M hp hk hs ho 1 2
    (by decide) (by decide) (by decide)
  have hm : 0 < P.card := Finset.card_pos.mpr hP
  have hx : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro hx0
    rw [hx0, Nat.zero_mul] at e01
    omega
  have hz : 0 < z := by
    apply Nat.pos_of_ne_zero
    intro hz0
    rw [hz0, Nat.mul_zero] at e02
    omega
  have hyz : y = z := Nat.mul_left_cancel hx (e01.trans e02.symm)
  have hxy : x = y := Nat.mul_right_cancel hz (e02.trans e12.symm)
  refine ⟨x, hx, ?_, ?_⟩
  · simpa only [← hxy] using e01.symm
  · intro r hr
    have hc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rfl
    · exact hxy.symm
    · exact hyz.symm.trans hxy.symm

/-- Exact count of same-parity pair incidences on all independent triples.
The remainder counts triples whose three parities all agree, twice. -/
theorem parity_cubic_identity (S : Finset ℕ) (t : ℕ)
    (h : ∀ r < 3, (bucket S r).card = t) :
    t * parityCapacity S true = t ^ 3 +
      2 * ((parityBucket S 0 0).card * (parityBucket S 1 0).card *
        (parityBucket S 2 0).card +
        (parityBucket S 0 1).card * (parityBucket S 1 1).card *
        (parityBucket S 2 1).card) := by
  have h0 := (parityBucket_card_sum S 0).trans (h 0 (by decide))
  have h1 := (parityBucket_card_sum S 1).trans (h 1 (by decide))
  have h2 := (parityBucket_card_sum S 2).trans (h 2 (by decide))
  simp [parityCapacity, pairCapacity]
  have key : ∀ e0 o0 e1 o1 e2 o2 t : ℕ,
      e0 + o0 = t → e1 + o1 = t → e2 + o2 = t →
      t * (e0 * e1 + o0 * o1 + (e0 * e2 + o0 * o2) + (e1 * e2 + o1 * o2)) =
        t ^ 3 + 2 * (e0 * e1 * e2 + o0 * o1 * o2) := by
    intro e0 o0 e1 o1 e2 o2 u h0 h1 h2
    calc
      _ = (e2 + o2) * (e0 * e1 + o0 * o1) +
          (e1 + o1) * (e0 * e2 + o0 * o2) +
          (e0 + o0) * (e1 * e2 + o1 * o2) := by
        rw [h0, h1, h2]
        ring
      _ = (e0 + o0) * (e1 + o1) * (e2 + o2) +
          2 * (e0 * e1 * e2 + o0 * o1 * o2) := by ring
      _ = _ := by
        rw [h0, h1, h2]
        ring
  exact key
    (parityBucket S 0 0).card (parityBucket S 0 1).card
    (parityBucket S 1 0).card (parityBucket S 1 1).card
    (parityBucket S 2 0).card (parityBucket S 2 1).card t h0 h1 h2

/-- Under saturation there are distinct residue buckets with all elements
even and all elements odd respectively. No per-vertex incidence count is needed. -/
theorem pure_opposite_buckets (S : Finset ℕ) (t : ℕ) (ht : 0 < t)
    (h : ∀ r < 3, (bucket S r).card = t)
    (hs : parityCapacity S true = t * t) :
    ∃ r s : ℕ, r < 3 ∧ s < 3 ∧ r ≠ s ∧
      (∀ x ∈ bucket S r, x % 2 = 0) ∧ (∀ y ∈ bucket S s, y % 2 = 1) := by
  have hc := parity_cubic_identity S t h
  rw [hs] at hc
  have ht3 : t * (t * t) = t ^ 3 := by ring
  rw [ht3] at hc
  have hz0 : (parityBucket S 0 0).card * (parityBucket S 1 0).card *
      (parityBucket S 2 0).card = 0 := by omega
  have hz1 : (parityBucket S 0 1).card * (parityBucket S 1 1).card *
      (parityBucket S 2 1).card = 0 := by omega
  have he : ∃ r < 3, (parityBucket S r 1).card = 0 := by
    rcases mul_eq_zero.mp hz1 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩
  have ho : ∃ s < 3, (parityBucket S s 0).card = 0 := by
    rcases mul_eq_zero.mp hz0 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by decide, h0⟩
      · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩
  obtain ⟨r, hr, hre⟩ := he
  obtain ⟨s, hs', hso⟩ := ho
  have hne : r ≠ s := by
    intro heq
    subst s
    have hd := parityBucket_card_sum S r
    rw [hre, hso, h r hr] at hd
    omega
  refine ⟨r,s,hr,hs',hne,?_,?_⟩
  · intro x hx
    by_contra hn
    have hx' : x ∈ parityBucket S r 1 := Finset.mem_filter.mpr ⟨hx, by omega⟩
    have hp := Finset.card_pos.mpr ⟨x, hx'⟩
    omega
  · intro y hy
    by_contra hn
    have hy' : y ∈ parityBucket S s 0 := Finset.mem_filter.mpr ⟨hy, by omega⟩
    have hp := Finset.card_pos.mpr ⟨y, hy'⟩
    omega


/-- The original pick map is injective on every pair of distinct residues. -/
theorem pick_pair_injOn (P : Finset ℕ) (a r s : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hr : r < 3) (hs : s < 3) (hne : r ≠ s) :
    Set.InjOn (fun p => (pick (start a p) p r, pick (start a p) p s)) P := by
  intro p hpp q hqq he
  have hpp' := hp p hpp
  have hqq' := hp q hqq
  have hop := hpp'.1.eq_two_or_odd.resolve_left (by omega)
  have hoq := hqq'.1.eq_two_or_odd.resolve_left (by omega)
  have hpr := pick_mod (a := start a p) (r := r)
    (prime_mod_three_ne_zero hpp'.1 hpp'.2) hr
  have hps := pick_mod (a := start a p) (r := s)
    (prime_mod_three_ne_zero hpp'.1 hpp'.2) hs
  have hneq : pick (start a p) p r ≠ pick (start a p) p s := by
    intro hh
    rw [hh] at hpr
    exact hne (hpr.symm.trans hps)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  have hneq' : pick (start a q) q r ≠ pick (start a q) q s := by
    intro hh
    exact hneq (h1.trans (hh.trans h2.symm))
  have hg := triple_gap (pick_cases (start a p) p r) (pick_cases (start a p) p s) hneq
  have hg' := triple_gap (pick_cases (start a q) q r) (pick_cases (start a q) q s) hneq'
  change pick (start a p) p r = pick (start a q) q r at h1
  change pick (start a p) p s = pick (start a q) q s at h2
  rw [← h1, ← h2] at hg'
  exact odd_gap_unique hop hoq hg hg'

theorem pick_mem_bucket {P : Finset ℕ} {a k M p r : ℕ}
    (hp : p ∈ P) (hpp : p.Prime ∧ 3 < p ∧ p ≤ M)
    (hk : 3 * M ≤ k) (hr : r < 3) :
    pick (start a p) p r ∈ bucket (covered P a k) r := by
  exact Finset.mem_filter.mpr ⟨pick_covered hp hpp.1.pos hpp.2.2 hk,
    pick_mod (prime_mod_three_ne_zero hpp.1 hpp.2.1) hr⟩

/-- When its cardinal bound is tight, every cross-residue pair is covered
by a selected three-term prime progression. -/
theorem saturated_pair_surjective (P : Finset ℕ) (a k M r s : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hr : r < 3) (hs : s < 3) (hne : r ≠ s)
    (hcard : (bucket (covered P a k) r).card *
      (bucket (covered P a k) s).card = P.card)
    {x y : ℕ} (hx : x ∈ bucket (covered P a k) r)
    (hy : y ∈ bucket (covered P a k) s) :
    ∃ p ∈ P, pick (start a p) p r = x ∧ pick (start a p) p s = y := by
  classical
  let f : ℕ → ℕ × ℕ := fun p => (pick (start a p) p r, pick (start a p) p s)
  have hinj := pick_pair_injOn P a r s (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)
    hr hs hne
  have hsub : P.image f ⊆ bucket (covered P a k) r ×ˢ bucket (covered P a k) s := by
    intro z hz
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr
      ⟨pick_mem_bucket hp' (hp p hp') hk hr, pick_mem_bucket hp' (hp p hp') hk hs⟩
  have he : P.image f = bucket (covered P a k) r ×ˢ bucket (covered P a k) s := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hc : (P.image f).card = P.card := Finset.card_image_of_injOn hinj
    rw [Finset.card_product, hcard, hc]
  have hm : (x, y) ∈ P.image f := he.symm ▸ Finset.mem_product.mpr ⟨hx, hy⟩
  obtain ⟨p, hp', hpe⟩ := Finset.mem_image.mp hm
  exact ⟨p,hp',congrArg Prod.fst hpe,congrArg Prod.snd hpe⟩

/-- With odd spacing, same-parity members of a distinct AP triple are
its two endpoints. The opposite-parity member is its midpoint. -/
theorem odd_AP_midpoint {a p x y z : ℕ} (hp : p % 2 = 1)
    (hx : x = a ∨ x = a + p ∨ x = a + 2 * p)
    (hy : y = a ∨ y = a + p ∨ y = a + 2 * p)
    (hz : z = a ∨ z = a + p ∨ z = a + 2 * p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpar : x % 2 = z % 2) :
    x + z = 2 * y := by
  rcases hx with h | h | h <;> rcases hy with h' | h' | h' <;>
    rcases hz with h'' | h'' | h'' <;> omega

/-- A translated and doubled affine correspondence identifies both
extrema, even when the witnesses are not explicitly given as functions. -/
theorem affine_pair_extrema (X Y : Finset ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) (z : ℕ)
    (hxy : ∀ x ∈ X, ∃ y ∈ Y, z + x = 2 * y)
    (hyx : ∀ y ∈ Y, ∃ x ∈ X, z + x = 2 * y) :
    z + X.min' hX = 2 * Y.min' hY ∧ z + X.max' hX = 2 * Y.max' hY := by
  obtain ⟨y, hy, e1⟩ := hxy _ (Finset.min'_mem X hX)
  obtain ⟨x, hx, e2⟩ := hyx _ (Finset.min'_mem Y hY)
  obtain ⟨v, hv, e3⟩ := hxy _ (Finset.max'_mem X hX)
  obtain ⟨u, hu, e4⟩ := hyx _ (Finset.max'_mem Y hY)
  have a := Finset.min'_le Y y hy
  have b := Finset.min'_le X x hx
  have c := Finset.le_max' Y v hv
  have d := Finset.le_max' X u hu
  omega

/-- If every third-bucket member gives the appropriate affine extrema
identities, equal bucket sizes force the third bucket to be a singleton. -/
theorem affine_extrema_rigidity (X Y Z : Finset ℕ) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hcard : X.card = Z.card)
    (hE : ∀ z ∈ Z, z % 2 = 0 →
      z + X.min' hX = 2 * Y.min' hY ∧ z + X.max' hX = 2 * Y.max' hY)
    (hO : ∀ z ∈ Z, z % 2 = 1 →
      z + Y.min' hY = 2 * X.min' hX ∧ z + Y.max' hY = 2 * X.max' hX) :
    Z.card ≤ 1 := by
  by_contra hn
  have hn' : ¬ ∀ u ∈ Z, ∀ v ∈ Z, u = v := fun h => hn (Finset.card_le_one.mpr h)
  push Not at hn'
  obtain ⟨u,hu,v,hv,huv⟩ := hn'
  by_cases pu : u % 2 = 0 <;> by_cases pv : v % 2 = 0
  · have h1 := hE u hu pu
    have h2 := hE v hv pv
    omega
  · have h1 := hE u hu pu
    have h2 := hO v hv (by omega)
    have hsame : X.min' hX = X.max' hX := by omega
    have hc : X.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have ha1 := Finset.min'_le X a ha
      have ha2 := Finset.le_max' X a ha
      have hb1 := Finset.min'_le X b hb
      have hb2 := Finset.le_max' X b hb
      omega
    omega
  · have h1 := hO u hu (by omega)
    have h2 := hE v hv pv
    have hsame : X.min' hX = X.max' hX := by omega
    have hc : X.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      have ha1 := Finset.min'_le X a ha
      have ha2 := Finset.le_max' X a ha
      have hb1 := Finset.min'_le X b hb
      have hb2 := Finset.le_max' X b hb
      omega
    omega
  · have h1 := hO u hu (by omega)
    have h2 := hO v hv (by omega)
    omega


private theorem pick_affine_relation {a p r s u : ℕ} (hprime : p.Prime) (hgt : 3 < p)
    (hr : r < 3) (hs : s < 3) (hu : u < 3)
    (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u)
    (hx : pick (start a p) p r % 2 = 0)
    (hy : pick (start a p) p s % 2 = 1) :
    if pick (start a p) p u % 2 = 0 then
      pick (start a p) p u + pick (start a p) p r = 2 * pick (start a p) p s
    else
      pick (start a p) p u + pick (start a p) p s = 2 * pick (start a p) p r := by
  have hpmod := prime_mod_three_ne_zero hprime hgt
  have hop := hprime.eq_two_or_odd.resolve_left (by omega)
  have hmr := pick_mod (a := start a p) hpmod hr
  have hms := pick_mod (a := start a p) hpmod hs
  have hmu := pick_mod (a := start a p) hpmod hu
  have hneq1 : pick (start a p) p r ≠ pick (start a p) p s := by
    intro he
    rw [he] at hmr
    exact hrs (hmr.symm.trans hms)
  have hneq2 : pick (start a p) p r ≠ pick (start a p) p u := by
    intro he
    rw [he] at hmr
    exact hru (hmr.symm.trans hmu)
  have hneq3 : pick (start a p) p s ≠ pick (start a p) p u := by
    intro he
    rw [he] at hms
    exact hsu (hms.symm.trans hmu)
  split_ifs with hz
  · have h := odd_AP_midpoint hop (pick_cases (start a p) p r)
      (pick_cases (start a p) p s) (pick_cases (start a p) p u)
      hneq1 hneq2 hneq3 (hx.trans hz.symm)
    omega
  · have h := odd_AP_midpoint hop (pick_cases (start a p) p s)
      (pick_cases (start a p) p r) (pick_cases (start a p) p u)
      hneq1.symm hneq3 hneq2 (by omega)
    omega

/-- The native saturated pair maps supply affine correspondences from any
third-bucket value to both pure opposite-parity buckets. -/
theorem saturated_affine_pairs (P : Finset ℕ) (a k M r s u : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hr : r < 3) (hs : s < 3) (hu : u < 3)
    (hrs : r ≠ s) (hru : r ≠ u) (hsu : s ≠ u)
    (he : parityCapacity (covered P a k) true = P.card)
    (ho : parityCapacity (covered P a k) false = 2 * P.card)
    (hX : ∀ x ∈ bucket (covered P a k) r, x % 2 = 0)
    (hY : ∀ y ∈ bucket (covered P a k) s, y % 2 = 1)
    {z : ℕ} (hz : z ∈ bucket (covered P a k) u) :
    (∀ x ∈ bucket (covered P a k) r,
      ∃ y ∈ bucket (covered P a k) s,
        if z % 2 = 0 then z + x = 2 * y else z + y = 2 * x) ∧
    (∀ y ∈ bucket (covered P a k) s,
      ∃ x ∈ bucket (covered P a k) r,
        if z % 2 = 0 then z + x = 2 * y else z + y = 2 * x) := by
  have hsat := parity_saturated_pairs P a k M hp hk he ho
  constructor
  · intro x hx
    obtain ⟨p,hp',hpx,hpz⟩ := saturated_pair_surjective P a k M r u hp hk hr hu hru
      (hsat r u hr hu hru) hx hz
    have hpy := pick_mem_bucket (a := a) hp' (hp p hp') hk hs
    have hpx' := pick_mem_bucket (a := a) hp' (hp p hp') hk hr
    have h := pick_affine_relation (a := a) (hp p hp').1 (hp p hp').2.1
      hr hs hu hrs hru hsu (hX _ hpx') (hY _ hpy)
    refine ⟨_, hpy, ?_⟩
    rwa [hpx, hpz] at h
  · intro y hy
    obtain ⟨p,hp',hpy,hpz⟩ := saturated_pair_surjective P a k M s u hp hk hs hu hsu
      (hsat s u hs hu hsu) hy hz
    have hpx := pick_mem_bucket (a := a) hp' (hp p hp') hk hr
    have hpy' := pick_mem_bucket (a := a) hp' (hp p hp') hk hs
    have h := pick_affine_relation (a := a) (hp p hp').1 (hp p hp').2.1
      hr hs hu hrs hru hsu (hX _ hpx) (hY _ hpy')
    refine ⟨_, hpx, ?_⟩
    rwa [hpy, hpz] at h

/-- Simultaneous parity equality forces one selected prime and exactly three
covered positions. The empty-prime case is intentionally excluded. -/
theorem parity_equality_rigid (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hP : P.Nonempty)
    (he : parityCapacity (covered P a k) true = P.card)
    (ho : parityCapacity (covered P a k) false = 2 * P.card) :
    P.card = 1 ∧ (covered P a k).card = 3 := by
  let S := covered P a k
  obtain ⟨t,ht,hm,hb⟩ := parity_balanced P a k M hp hk hP he ho
  change parityCapacity S true = P.card at he
  have hs : parityCapacity S true = t * t := he.trans hm
  obtain ⟨r,s,hr,hs',hrs,hEven,hOdd⟩ := pure_opposite_buckets S t ht hb hs
  let u := 3-r-s
  have hu : u < 3 := by dsimp [u]; omega
  have hru : r ≠ u := by dsimp [u]; omega
  have hsu : s ≠ u := by dsimp [u]; omega
  let X := bucket S r
  let Y := bucket S s
  let Z := bucket S u
  have hcx : X.card = t := hb r hr
  have hcy : Y.card = t := hb s hs'
  have hcz : Z.card = t := hb u hu
  have hX : X.Nonempty := Finset.card_pos.mp (by omega)
  have hY : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hbound : Z.card ≤ 1 := by
    apply affine_extrema_rigidity X Y Z hX hY (hcx.trans hcz.symm)
    · intro z hz hzpar
      obtain ⟨hxy,hyx⟩ := saturated_affine_pairs P a k M r s u hp hk hr hs' hu
        hrs hru hsu he ho hEven hOdd hz
      apply affine_pair_extrema X Y hX hY z
      · intro x hx
        obtain ⟨y,hy,hrel⟩ := hxy x hx
        exact ⟨y,hy,by simpa [hzpar] using hrel⟩
      · intro y hy
        obtain ⟨x,hx,hrel⟩ := hyx y hy
        exact ⟨x,hx,by simpa [hzpar] using hrel⟩
    · intro z hz hzpar
      obtain ⟨hxy,hyx⟩ := saturated_affine_pairs P a k M r s u hp hk hr hs' hu
        hrs hru hsu he ho hEven hOdd hz
      have hn : ¬ z % 2 = 0 := by omega
      apply affine_pair_extrema Y X hY hX z
      · intro y hy
        obtain ⟨x,hx,hrel⟩ := hyx y hy
        exact ⟨x,hx,by simpa [hn] using hrel⟩
      · intro x hx
        obtain ⟨y,hy,hrel⟩ := hxy x hx
        exact ⟨y,hy,by simpa [hn] using hrel⟩
  have ht1 : t = 1 := by omega
  constructor
  · simpa [ht1] using hm
  · have hsum := bucket_card_sum S
    change S.card = 3
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), ht1] at hsum
    omega

/-- Exact equality characterization on a nonempty prime family. -/
theorem parity_equality_iff (P : Finset ℕ) (a k M : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ≤ M) (hk : 3 * M ≤ k)
    (hP : P.Nonempty) :
    (parityCapacity (covered P a k) true = P.card ∧
      parityCapacity (covered P a k) false = 2 * P.card) ↔
      P.card = 1 ∧ (covered P a k).card = 3 := by
  constructor
  · rintro ⟨he,ho⟩
    exact parity_equality_rigid P a k M hp hk hP he ho
  · rintro ⟨hm,hS⟩
    let S := covered P a k
    obtain ⟨p,hp'⟩ := hP
    have hnon (r : ℕ) (hr : r < 3) : 0 < (bucket S r).card :=
      Finset.card_pos.mpr ⟨_,pick_mem_bucket hp' (hp p hp') hk hr⟩
    have hsum := bucket_card_sum S
    change S.card = 3 at hS
    have h0 := hnon 0 (by decide)
    have h1 := hnon 1 (by decide)
    have h2 := hnon 2 (by decide)
    have e0 : (bucket S 0).card = 1 := by omega
    have e1 : (bucket S 1).card = 1 := by omega
    have e2 : (bucket S 2).card = 1 := by omega
    have s01 := pair_capacity_sum S 0 1
    have s02 := pair_capacity_sum S 0 2
    have s12 := pair_capacity_sum S 1 2
    rw [e0,e1] at s01
    rw [e0,e2] at s02
    rw [e1,e2] at s12
    have l1 := same_parity_capacity P a k M hp hk
    have l2 := opp_parity_capacity P a k M hp hk
    change P.card ≤ parityCapacity S true at l1
    change 2 * P.card ≤ parityCapacity S false at l2
    change parityCapacity S true = P.card ∧ parityCapacity S false = 2 * P.card
    unfold parityCapacity at l1 l2 ⊢
    omega

/-- A nonempty family with both capacity equalities. -/
theorem parity_rigid_control :
    parityCapacity (covered {5} 0 15) true = 1 ∧
      parityCapacity (covered {5} 0 15) false = 2 ∧
      (covered {5} 0 15).card = 3 := by decide

/-- Four covered multiples from one prime do not saturate both capacities. -/
theorem parity_extra_position_control :
    ¬ (parityCapacity (covered {5} 0 20) true = 1 ∧
      parityCapacity (covered {5} 0 20) false = 2) := by decide

end Erdos1143Residue
